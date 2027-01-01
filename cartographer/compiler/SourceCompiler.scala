//> using file Json.scala
//> using file Numeric.scala
package autoform.compiler

import io.shiftleft.codepropertygraph.generated.Cpg
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*
import scala.annotation.tailrec
import Json.*
import Numeric.*

/** A source compiler may be reused; each run owns fresh analysis and lowering state.
  * Its output is the existing neutral AST and census sidecar. */
final class SourceCompiler(cpg: Cpg, dataModel: String = "lp64", maxMethods: Int = 100000,
                           factsDir: String = "") {
  def run(out: String): Unit = new Compilation(cpg, dataModel, maxMethods, factsDir).run(out)
}

/** Per-run source facts and mutable lowering context. Initialization follows the
  * original exporter order; emission begins only after every field is initialized. */
private final class Compilation(cpg: Cpg, dataModel: String, maxMethods: Int,
                                factsDir: String) {

  // ---- oracle-backed fact tables (spec 011 Plan B) ----------------------------------
  //
  // Facts the CPG does not carry but an INDEPENDENT oracle (the C preprocessor or
  // compiler) established, read from `<factsDir>/layout/*.json` and `<factsDir>/stubs/*.json`
  // (`factsDir` param, else $AUTOFORM_FACTS_DIR; absent = no facts, the old behaviour).
  // Each table is validated (unknown fields are an error, never ignored) and its digest is
  // stamped into the export metadata, so an AST records which facts it relied on.
  val factsRoot: Option[os.Path] =
    Option(factsDir).filter(_.nonEmpty).orElse(sys.env.get("AUTOFORM_FACTS_DIR").filter(_.nonEmpty))
      .map(p => os.Path(p, os.pwd)).filter(os.isDir)
  val factsUsed = scala.collection.mutable.ListBuffer.empty[ujson.Obj]
  def sha256Hex(bytes: Array[Byte]): String =
    java.security.MessageDigest.getInstance("SHA-256").digest(bytes).map(b => f"${b & 0xff}%02x").mkString
  def loadFacts(rel: String): Option[ujson.Value] =
    factsRoot.map(_ / os.RelPath(rel)).filter(os.isFile).map { p =>
      val bytes = os.read.bytes(p)
      val j = ujson.read(bytes)
      factsUsed += ujson.Obj("file" -> rel, "sha256" -> sha256Hex(bytes))
      j
    }
  // A fact table is bound to the exact source tree it was derived from: its provenance
  // carries `treeDigest` (scripts/preprocess_oracle.py `tree_digest`: sha256 over the sorted
  // lines `relpath<TAB>sha256(content)` of every *.c/*.h/*.in under the parsed root), and it
  // is loaded only if the tree recorded in this CPG has the same digest. Keyed by file, line
  // and code, a table applied to another revision could otherwise hand a stale `sizeof` to a
  // site whose struct changed.
  lazy val sourceTreeDigest: Option[String] = scala.util.Try {
    val root = os.Path(cpg.metaData.root.head, os.pwd)
    val files = os.walk(root, skip = p => p.last.startsWith("."))
      .filter(p => os.isFile(p) && Set("c", "h", "in").contains(p.ext))
      .map(p => (p.relativeTo(root).toString, p)).sortBy(_._1)
    val sb = new StringBuilder
    files.foreach { case (rel, p) => sb.append(rel).append('\t').append(sha256Hex(os.read.bytes(p))).append('\n') }
    sha256Hex(sb.toString.getBytes("UTF-8"))
  }.toOption
  val factsRejected = scala.collection.mutable.ListBuffer.empty[ujson.Obj]
  def treeBoundFacts(rel: String): Option[ujson.Value] = loadFacts(rel).filter { j =>
    val want = j.obj.get("_provenance").flatMap(_.obj.get("treeDigest")).map(_.str)
    val ok = want.isDefined && want == sourceTreeDigest
    if (!ok) factsRejected += ujson.Obj("file" -> rel, "reason" ->
      (if (want.isEmpty) "no treeDigest in provenance" else "source tree digest differs (" + sourceTreeDigest.getOrElse("unknown") + ")"))
    ok
  }

  def requireFields(where: String, o: ujson.Value, allowed: Set[String]): Unit = {
    val unknown = o.obj.keySet.diff(allowed)
    if (unknown.nonEmpty)
      throw new IllegalArgumentException(s"$where: unknown field(s) ${unknown.mkString(", ")}")
  }

  // `layout/darkif.json` (scripts/preprocess_oracle.py): zero-child blocks whose text the
  // C preprocessor removes under the recorded configuration, keyed `relpath:line`, each
  // with the block code's digest so an entry never matches a changed block.
  val darkBlocksByLine: Map[Int, List[(String, String)]] = treeBoundFacts("layout/darkif.json").map { j =>
    requireFields("layout/darkif.json", j, Set("_provenance", "blocks"))
    j("blocks").obj.toList.flatMap { case (k, v) =>
      requireFields("layout/darkif.json " + k, v, Set("dark", "codeSha256", "method", "why"))
      val i = k.lastIndexOf(':')
      if (v("dark").bool) List((k.drop(i + 1).toInt, (k.take(i), v("codeSha256").str))) else Nil
    }.groupMap(_._1)(_._2)
  }.getOrElse(Map.empty)
  // Fact keys use the file path relative to the parsed tree, which is how c2cpg records
  // METHOD.filename; an absolute or differently rooted path simply never matches.
  def isDarkBlock(b: Block): Boolean = darkBlocksByLine.nonEmpty && b.lineNumber.exists { line =>
    val file = Option(currentFile).getOrElse("")
    darkBlocksByLine.getOrElse(line, Nil).exists { case (rel, sha) =>
      file == rel && sha == sha256Hex(b.code.getBytes("UTF-8"))
    }
  }

  // `layout/sizeof.json` (scripts/layout_probe.py): the C compiler's value of a `sizeof`
  // expression evaluated in place, at one source site (`relpath:line` + the call's exact
  // code), agreed on by two LP64 targets. Consulted before the exporter's own layout
  // computation; a disagreement with it is recorded in the export metadata.
  // It also carries type-keyed answers for sites inside macro expansions: `types`
  // (`sizeof(T)` at the end of the file) and `offsets` (`__builtin_offsetof(T, path)`),
  // each per file, refused by the oracle where T is redeclared inside a function.
  val layoutTable: Option[ujson.Value] = treeBoundFacts("layout/sizeof.json").map { j =>
    requireFields("layout/sizeof.json", j, Set("_provenance", "sites", "types", "offsets")); j }
  // `layout/types.json` (scripts/type_probe.py): the C compiler's type of an expression,
  // keyed `relpath:line` then the expression's text without whitespace. Used only where
  // the exporter's own typing found nothing (see `staticTypeOf`, `numericType`).
  val exprTypeFacts: Map[(String, String), String] = treeBoundFacts("layout/types.json").map { j =>
    requireFields("layout/types.json", j, Set("_provenance", "exprs"))
    j("exprs").obj.iterator.flatMap { case (site, m) =>
      m.obj.iterator.map { case (code, t) => (site, code) -> t.str } }.toMap
  }.getOrElse(Map.empty)
  // `layout/constants.json` (scripts/const_probe.py): the C compiler's value of a name no
  // analysed file defines, keyed by file and name, as (type tag, value).
  val constantFacts: Map[(String, String), (String, BigInt)] = treeBoundFacts("layout/constants.json").map { j =>
    requireFields("layout/constants.json", j, Set("_provenance", "values"))
    j("values").obj.iterator.flatMap { case (rel, m) =>
      m.obj.iterator.map { case (name, v) => (rel, name) -> (v(0).str, BigInt(v(1).str)) } }.toMap
  }.getOrElse(Map.empty)
  // `layout/globals.json` (scripts/global_probe.py): the C compiler's starting value of
  // every file-scope variable, keyed by file and name; null where it has none.
  val globalFacts: Map[String, List[(String, ujson.Value)]] = treeBoundFacts("layout/globals.json").map { j =>
    requireFields("layout/globals.json", j, Set("_provenance", "globals", "statics"))
    j("globals").obj.toList.flatMap { case (rel, m) => m.obj.toList.map { case (name, v) => (name, (rel, v)) } }
      .groupMap(_._1)(_._2)
  }.getOrElse(Map.empty)
  val globalTableLoaded: Boolean = treeBoundFacts("layout/globals.json").isDefined
  // The same table's function-level `static`s: (file, function, name) -> (const, value).
  val staticFacts: Map[(String, String, String), (Boolean, ujson.Value)] =
    treeBoundFacts("layout/globals.json").flatMap(_.obj.get("statics")).map { j =>
      j.obj.toList.flatMap { case (rel, fns) => fns.obj.toList.flatMap { case (fn, names) =>
        names.obj.toList.map { case (name, v) => (rel, fn, name) -> (v("const").bool, v("value")) } } }.toMap
    }.getOrElse(Map.empty)
  def layoutInt(where: String, n: ujson.Value): Int = {
    val v = n.num
    if (v < 0 || v != v.floor || v > Int.MaxValue) throw new IllegalArgumentException(s"layout/sizeof.json $where: bad value $n")
    v.toInt
  }
  val sizeofSitesByLine: Map[Int, List[(String, String, Int)]] = layoutTable.map { j =>
    j.obj.get("sites").toList.flatMap(_.obj.toList).flatMap { case (k, v) =>
      val i = k.lastIndexOf(':')
      v.obj.toList.map { case (code, n) => (k.drop(i + 1).toInt, (k.take(i), code, layoutInt(k, n))) }
    }.groupMap(_._1)(_._2)
  }.getOrElse(Map.empty)
  def perFileTable(key: String): Map[(String, String), Int] = layoutTable.toList.flatMap { j =>
    j.obj.get(key).toList.flatMap(_.obj.toList).flatMap { case (rel, v) =>
      v.obj.toList.map { case (k, n) => (rel, k) -> layoutInt(rel + " " + k, n) } }
  }.toMap
  val sizeofTypes: Map[(String, String), Int] = perFileTable("types")
  val offsetofTypes: Map[(String, String), Int] = perFileTable("offsets")
  def oracleSizeof(c: Call): Option[Int] = c.lineNumber.flatMap { line =>
    val file = Option(currentFile).getOrElse("")
    sizeofSitesByLine.getOrElse(line, Nil).collectFirst { case (rel, code, n) if rel == file && code == c.code => n }
  }
  // `stubs/*.json` (contracts item 1): declarative stubs for typedefs whose header the
  // frontend never sees (jni.h, tcl.h). Each entry is `{name, kind: scalar|pointer,
  // int?: i8..u64, source}`; the width must come from a normative source named in
  // `source` (an ABI specification, or a header under the recorded data model), never a
  // guess. Consulted only where the CPG's own alias chain ends without an answer, so a
  // stub can never override a type the frontend resolved.
  val typeStubs: Map[String, ujson.Value] = factsRoot.toList.flatMap { root =>
    val dir = root / "stubs"
    if (!os.isDir(dir)) Nil
    else os.list(dir).filter(_.ext == "json").sortBy(_.last).toList.flatMap { p =>
      val rel = "stubs/" + p.last
      loadFacts(rel).toList.flatMap { j =>
        requireFields(rel, j, Set("_provenance", "types"))
        j("types").arr.toList.map { e =>
          requireFields(rel + " " + e.obj.get("name").map(_.str).getOrElse("?"), e,
                        Set("name", "kind", "int", "source", "note"))
          val kind = e("kind").str
          if (!Set("scalar", "pointer").contains(kind) || e.obj.get("source").forall(_.str.trim.isEmpty) ||
              (kind == "scalar") != e.obj.contains("int") ||
              e.obj.get("int").exists(w => !intTypeNames.values.toSet.contains(w.str)))
            throw new IllegalArgumentException(s"$rel: malformed stub ${ujson.write(e)}")
          e("name").str -> e
        }
      }
    }
  }.toMap
  def stubInt(t: String): Option[String] =
    typeStubs.get(t).filter(_("kind").str == "scalar").map(_("int").str)
  def stubPointer(t: String): Boolean = typeStubs.get(t).exists(_("kind").str == "pointer")

  // Facts this export needed but no table answered (or that it wants cross-checked):
  // written to `<ast>.meta.json` `factRequests` for the oracles to answer next time.
  val factRequests = scala.collection.mutable.LinkedHashSet.empty[(String, String, Int, String)]
  // `++`/`--` nodes already run ahead of their statement, by node id: the value each stands for.
  val hoistedIncrements = scala.collection.mutable.Map.empty[Long, ujson.Obj]
  val typeFactRequests = scala.collection.mutable.LinkedHashSet.empty[(String, String, String, String)]
  def requestable(ty: String): Boolean = ty.trim.matches("""[A-Za-z_]\w*(\[\d+\])*""") &&
    !Set("struct", "union", "enum", "ANY", "void").contains(ty.trim.takeWhile(_ != '['))
  def oracleSizeofType(ty: String): Option[Int] =
    if (!requestable(ty)) None else sizeofTypes.get((Option(currentFile).getOrElse(""), ty.trim))

  /** `&((T *)0)->path` (the classic `offsetof` expansion, possibly under pointer casts):
    * the type name and member path, if the text has exactly that shape. */
  val offsetofIdiomRe = """^&\s*\(\s*\(\s*(?:struct\s+|union\s+)?([A-Za-z_]\w*)\s*\*\s*\)\s*0\s*\)\s*->\s*([A-Za-z_]\w*(?:\s*(?:\.\s*[A-Za-z_]\w*|\[\s*\d+\s*\]))*)\s*$""".r
  def offsetofIdiom(n0: AstNode): Option[(String, String)] = {
    def strip(n0: AstNode): AstNode = {
      var n = n0
      while (isOp(n, "<operator>.cast") && kidsOf(n).size == 2) n = kidsOf(n)(1)
      n
    }
    def idiom(n: AstNode): Option[(String, String)] =
      if (!isOp(n, "<operator>.addressOf")) None
      else n.code.trim match {
        case offsetofIdiomRe(t, path) => Some((t, path.replaceAll("\\s+", "")))
        case _ => None
      }
    // `(char *)&((T *)0)->f - (char *)0` (SQLite's own `offsetof` fallback): a difference
    // of two BYTE pointers is a byte count, so only when both sides are cast to one.
    def byteCast(n: AstNode): Boolean = isOp(n, "<operator>.cast") && kidsOf(n).size == 2 &&
      n.code.trim.matches("""(?s)\(\s*(const\s+)?((unsigned|signed)\s+)?(char|u8)\s*\*\s*\).*""")
    val n = strip(n0)
    if (isOp(n, "<operator>.subtraction") && kidsOf(n).size == 2) {
      val List(a, b) = kidsOf(n)
      if (byteCast(a) && byteCast(b) && isNullLiteral(kidsOf(b)(1)) && strip(b).isInstanceOf[Literal])
        idiom(strip(a))
      else None
    } else idiom(n)
  }
  val layoutDisagreements = scala.collection.mutable.ListBuffer.empty[ujson.Obj]
  // Per distinct aggregate `sizeof` site: did the oracle and the exporter's own layout agree?
  val layoutSiteOutcome = scala.collection.mutable.LinkedHashMap.empty[(String, Int, String), String]

  /** Spec 011 T070: an integer cast (to width `w`) of the `offsetof` idiom is the C
    * compiler's constant offset (`layout/sizeof.json` `offsets`), or None (and a request
    * is recorded) when the idiom is present but unanswered, or absent. */
  def offsetofCast(w: String, operand: AstNode): Option[ujson.Obj] =
    if (!c2cpgFile) None
    else offsetofIdiom(operand).flatMap { case (t, path) =>
      val file = Option(currentFile).getOrElse("")
      typeFactRequests += (("offsetof", file, t, path))
      offsetofTypes.get((file, t + "|" + path)).map(off =>
        ujson.Obj("k" -> "unop", "op" -> ("cast:" + w), "a" -> intLit(off)))
    }

  // Frontends use both <operator> and <operators> for the same built-in
  // operations (C compound bitwise/modulo assignments and JavaScript shifts).
  // Normalize reads at one boundary so type recovery, effect analysis and
  // expression/statement lowering agree. The CPG itself remains unchanged.
  def canonicalOperatorName(name: String): String =
    if (name.startsWith("<operators>.")) "<operator>." + name.stripPrefix("<operators>.")
    else name

  def callName(c: Call): String = canonicalOperatorName(c.methodFullName)

  // `seqOf` and `moduleObjectsInit` (below) both fold a flat statement list into a
  // right-nested `"seq"` chain; `maxSeqChainLen` tracks the longest one either producer
  // has built so far. Declared here (rather than next to `writeJson`, which uses it) so
  // every use -- including `moduleObjectsInit`'s, which appears earlier in this file --
  // is a backward, not forward, reference; Scala's forward-reference check otherwise
  // rejects a `def` defined before this `var` reading it. See `writeJson`'s own comment
  // (search "seqChainCompactThreshold") for what this threshold is actually for.
  var maxSeqChainLen = 0
  val seqChainCompactThreshold = 1000

  // CPG operator name -> Core binary operator.
  //
  // `floorDiv` is Python's `//`. It maps to "/" because the Core semantics is
  // dialect-parameterized: `Dialect.python` already floors, `Dialect.cLike` truncates.
  //
  // `<operator>.and` / `.or` / `.xor` / the shifts are **bitwise**, not logical
  // (`logicalAnd` / `logicalOr` are the logical ones). They used to be mapped to
  // `"&&"`/`"||"`, which returned a boolean where C returns a number, and they were then
  // deliberately left *unmapped* because a hole beats a silent wrong answer. They are now
  // mapped to their own operator strings — `"&"`, `"|"`, `"^"`, `"<<"` — which
  // `applyBinop` implements with `NumConfig.band`/`bor`/`bxor`/`shl`, i.e. genuine
  // two's-complement bit operations at the dialect's width. They are *not* aliases of the
  // logical operators and must never become so.
  //
  // `>>` is absent from this table on purpose: it is two operators wearing one spelling
  // (arithmetic on a signed operand, logical on an unsigned one) and needs the operand's
  // static type to choose. See `shiftRightExpr`.
  val binops = Map(
    "<operator>.addition" -> "+", "<operator>.subtraction" -> "-",
    "<operator>.multiplication" -> "*", "<operator>.division" -> "/",
    "<operator>.floorDiv" -> "//",
    "<operator>.modulo" -> "%", "<operator>.lessThan" -> "<",
    "<operator>.lessEqualsThan" -> "<=", "<operator>.greaterThan" -> ">",
    "<operator>.greaterEqualsThan" -> ">=", "<operator>.equals" -> "==",
    "<operator>.notEquals" -> "!=", "<operator>.logicalAnd" -> "&&",
    "<operator>.logicalOr" -> "||",
    // Bitwise. See the note above: these are not `&&`/`||`.
    "<operator>.and" -> "&", "<operator>.or" -> "|", "<operator>.xor" -> "^",
    "<operator>.shiftLeft" -> "<<"
  )
  val rightShiftOps = Set("<operator>.arithmeticShiftRight", "<operator>.logicalShiftRight")

  val assignRightShiftOps = Set("<operator>.assignmentArithmeticShiftRight",
                                "<operator>.assignmentLogicalShiftRight")

  /** Augmented assignment operators, `x op= e`, mapped to the binary operator they
    * expand to. `>>=` is absent for the reason `>>` is: it needs the target's type, and
    * `shiftRightOp` supplies it. */
  val augOps = Map(
    "<operator>.assignmentPlus" -> "+", "<operator>.assignmentMinus" -> "-",
    "<operator>.assignmentMultiplication" -> "*", "<operator>.assignmentDivision" -> "/",
    "<operator>.assignmentFloorDiv" -> "//",
    "<operator>.assignmentModulo" -> "%",
    "<operator>.assignmentAnd" -> "&", "<operator>.assignmentOr" -> "|",
    "<operator>.assignmentXor" -> "^", "<operator>.assignmentShiftLeft" -> "<<"
  )

  // Operators whose Core meaning is wrong when an operand is a C `char*`. `+`/`-` are
  // pointer arithmetic, not concatenation; the orderings and equalities compare
  // addresses, not contents. Each keeps its own hole label so the cause is separable in
  // the ledger.
  val cStringUnsafe = Map(
    "<operator>.addition"           -> "cstr:pointer-arith",
    "<operator>.subtraction"        -> "cstr:pointer-arith",
    "<operator>.assignmentPlus"     -> "cstr:pointer-arith",
    "<operator>.assignmentMinus"    -> "cstr:pointer-arith",
    "<operator>.lessThan"           -> "cstr:address-compare",
    "<operator>.lessEqualsThan"     -> "cstr:address-compare",
    "<operator>.greaterThan"        -> "cstr:address-compare",
    "<operator>.greaterEqualsThan"  -> "cstr:address-compare",
    "<operator>.equals"             -> "cstr:address-equality",
    "<operator>.notEquals"          -> "cstr:address-equality"
  )

  // `<operator>.not` is **`~`**, not `!`. Joern's `logicalNot` is `!`; `not` is the
  // bitwise complement, in C, C++, Java and Python alike (`~x` in all four). Mapping it
  // to `"!"` — as this file did — turned `~CRYPTO_ALG_TYPE_MASK` into a boolean, and
  // `flags & ~MASK` into `flags && false`. That is the same mistake as `<operator>.and`
  // in its unary form, and it was live on every corpus, Python included.
  val unops = Map(
    "<operator>.minus" -> "-", "<operator>.logicalNot" -> "!", "<operator>.not" -> "~",
    "<operator>.bitNot" -> "~"
  )

  // ---- parameter star-ness ---------------------------------------------------
  //
  // `def f(*args, **kwargs)` is only half visible in the CPG: pysrc2cpg sets IS_VARIADIC
  // on `*args` and sets **nothing** on `**kwargs`, whose node is indistinguishable from an
  // ordinary parameter by any graph property. What *is* present is OFFSET, the parameter
  // name's byte offset in its source file, and the stars sit immediately before it. So the
  // discriminator is read from the source text rather than guessed at.
  //
  // This makes the exporter require the source tree that the CPG was built from. That is
  // a real new precondition, and it fails loudly (below) rather than quietly emitting a
  // `**kwargs` as a positional parameter -- which would be a silent mistranslation of
  // exactly the kind the hole mechanism exists to prevent.
  val srcRoot = cpg.metaData.root.l.headOption.getOrElse("")
  val fileTextCache = collection.mutable.Map.empty[String, Option[String]]
  def fileText(fn: String): Option[String] = fileTextCache.getOrElseUpdate(fn, {
    val cands = List(os.Path(srcRoot, os.pwd) / os.RelPath(fn), os.Path(fn, os.pwd))
    cands.find(p => os.exists(p) && os.isFile(p)).map(os.read(_))
  })

  // pysrc2cpg omits except headers, including their types, aliases and source
  // positions. Recover them with Python's parser, never by guessing from CATCH's
  // body text. This isolated process parses source as data; it does not import or
  // execute the target. Keep it embedded so direct Joern invocations and installed
  // workspaces use exactly the same decoder without a working-directory dependency.
  val pythonHandlerDecoder = """
import ast, builtins, collections, json, struct, symtable, sys
source = sys.stdin.read()
tree = ast.parse(source)
# `raise X from Y` sets `__cause__` on the raised exception. Core represents an
# exception as the *name* of its class, so there is no object to carry a cause and no
# way to read one back -- which makes the assignment unobservable, but only if nothing
# tries to observe it. Checked rather than assumed: if this module touches any of the
# chaining attributes, every `raise ... from ...` in it keeps holing.
# Module names bound by an import in this file. A dotted default whose base is one of
# these is a module attribute -- `timer=time.monotonic` -- and the exporter may bind it to
# the same opaque marker `absentModule` uses, rather than holing the whole signature.
_imported_modules = set()
for _n in ast.walk(tree):
    if isinstance(_n, ast.Import):
        for _a in _n.names:
            _imported_modules.add((_a.asname or _a.name).split('.')[0])
    elif isinstance(_n, ast.ImportFrom):
        for _a in _n.names:
            _imported_modules.add(_a.asname or _a.name)

# Module-scope import bindings, `bound name -> (level, module, attribute)`: `import a.b`
# binds `a` to module `a` (attribute None); `import a.b as z` binds `z` to `a.b`;
# `from m import X as Y` binds `Y` to attribute `X` of `m`, level counting the leading
# dots. A base class spelled through one of these is an imported class; the exporter
# resolves it to a corpus class or marks it external. A name bound to two DIFFERENT
# things by imports (`import os.path as os`, say), or by an import inside a block, is
# left out: which binding is live is a flow question. `import collections` beside
# `import collections.abc` binds `collections` once.
_import_bindings = {}
_import_binding_rows = {}
for _n in tree.body:
    _rows = []
    if isinstance(_n, ast.Import):
        for _a in _n.names:
            if _a.asname:
                _rows.append((_a.asname, (0, _a.name, None)))
            else:
                _rows.append((_a.name.split('.')[0], (0, _a.name.split('.')[0], None)))
    elif isinstance(_n, ast.ImportFrom):
        for _a in _n.names:
            if _a.name != '*':
                _rows.append((_a.asname or _a.name, (_n.level, _n.module or '', _a.name)))
    for _name, _row in _rows:
        _import_binding_rows.setdefault(_name, set()).add(_row)
        _import_bindings[_name] = _row

def imported_base(spelling, scopes):
    # `(level, module, attribute path)` when a base's root name is a module-level import
    # binding visible from the class statement, else None. The symbol must resolve to the
    # module scope (no local or enclosing binding) and be bound by exactly one import and
    # nothing else.
    root, *tail = spelling.split('.')
    for scope in reversed(scopes):
        try:
            symbol = scope.lookup(root)
        except KeyError:
            continue
        if scope is scopes[0]:
            break
        if symbol.is_local() or symbol.is_parameter():
            return None
    try:
        symbol = scopes[0].lookup(root)
    except KeyError:
        return None
    if not symbol.is_imported() or symbol.is_assigned() or symbol.is_parameter():
        return None
    if len(_import_binding_rows.get(root, ())) != 1:
        return None
    level, module, attribute = _import_bindings[root]
    path = ([] if attribute is None else [attribute]) + tail
    if not path:
        return None  # a bare module is not a class
    return {'level': level, 'module': module, 'attribute': '.'.join(path)}

# `id(func) -> enclosing function`, for the `nonlocal` box analysis.
_parent_function = {}
def _index_parents(node, current):
    for child in ast.iter_child_nodes(node):
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _parent_function[id(child)] = current
            _index_parents(child, child)
        else:
            _index_parents(child, current)
_index_parents(tree, None)

reads_exception_chain = any(
    isinstance(n, ast.Attribute)
    and n.attr in ('__cause__', '__context__', '__suppress_context__')
    for n in ast.walk(tree))
def lexical_scopes(source, tree):
    # Public symtable entries expose a name and line, but no column. Several
    # lambdas/comprehensions on one line therefore cannot be paired by position.
    # Give only those expressions separate lines in a metadata-only source copy.
    # Parentheses preserve scope and evaluation order; AST equality checks that
    # formatting really left the program unchanged before using its symbol table.
    # This avoids guessing CPython's child order (a lambda default, for example,
    # creates its scope before the enclosing lambda enters its own scope).
    original = symtable.symtable(source, '<source>', 'exec')
    pending, collisions = [original], set()
    while pending:
        children = pending.pop().get_children()
        counts = collections.Counter((child.get_name(), child.get_lineno()) for child in children)
        collisions.update(key for key, count in counts.items() if count > 1)
        pending.extend(children)
    if not collisions:
        return original, {}
    kinds = {ast.Lambda: 'lambda', ast.ListComp: 'listcomp', ast.SetComp: 'setcomp',
             ast.DictComp: 'dictcomp', ast.GeneratorExp: 'genexpr'}
    data = source.replace('\r\n', '\n').replace('\r', '\n').encode('utf-8')
    offsets, offset = [], 0
    for line in data.split(b'\n'):
        offsets.append(offset)
        offset += len(line) + 1
    openings, closings = collections.Counter(), collections.Counter()
    for node in ast.walk(tree):
        if (kinds.get(type(node)), getattr(node, 'lineno', None)) in collisions:
            openings[offsets[node.lineno - 1] + node.col_offset] += 1
            closings[offsets[node.end_lineno - 1] + node.end_col_offset] += 1
    pieces, previous = [], 0
    for position in sorted(openings.keys() | closings.keys()):
        pieces.extend((data[previous:position], b'\n)' * closings[position],
                       b'(\n' * openings[position]))
        previous = position
    pieces.append(data[previous:])
    formatted = b''.join(pieces).decode('utf-8')
    try:
        parsed = ast.parse(formatted)
    except SyntaxError:
        # A pre-3.12 f-string can forbid newlines inside its expression. Preserve
        # the original table and its conservative ambiguity refusal in that case.
        return original, {}
    if ast.dump(tree, include_attributes=False) != ast.dump(parsed, include_attributes=False):
        raise ValueError('scope formatting changed the Python AST')
    lines = {id(before): after.lineno
             for before, after in zip(ast.walk(tree), ast.walk(parsed))
             if hasattr(before, 'lineno')}
    return symtable.symtable(formatted, '<scope-metadata>', 'exec'), lines

symbols, scope_lines = lexical_scopes(source, tree)
exceptions = {name: value for name, value in vars(builtins).items()
              if isinstance(value, type) and issubclass(value, BaseException)}
# These are Stdlib.excNames, the exception constructors represented by Core. Keep
# emitted dispatch stable across Python releases which add other builtin classes.
# The actual inheritance relation comes from the parser runtime's builtin classes.
represented = '''Exception BaseException ArithmeticError AssertionError AttributeError
EOFError FloatingPointError ImportError IndentationError IndexError KeyError
KeyboardInterrupt LookupError MemoryError NameError NotImplementedError OverflowError
RecursionError ReferenceError RuntimeError StopIteration StopAsyncIteration SyntaxError
SystemError SystemExit TypeError UnboundLocalError ValueError ZeroDivisionError'''.split()
# The builtin exception hierarchy, read off the parser runtime's classes (library
# reference, "Built-in Exceptions", "Exception hierarchy"): builtin name -> its builtin
# ancestors' names. Emitted once per file so the exporter can close a handler's accepted
# set over the corpus's own exception classes -- reference §8.4.1: a handler matches "the
# class or a non-virtual base class of the exception object, or a tuple that contains such
# a class", and a class the corpus defines has a base chain like any other.
exception_bases = {name: [b.__name__ for b in value.__mro__[1:] if b is not object]
                   for name, value in exceptions.items()}
tries, raises, class_refs, signatures, properties = {}, {}, {}, {}, set()
genexpressions = {}
# A bare annotation (`self.name: str`, no value) binds nothing. CPython evaluates the
# target's sub-expressions but never its final load or store (Language Reference
# §7.2.2), and the annotation itself only outside a function body and only without
# `from __future__ import annotations`. Keyed like `raises`; the exporter lowers it.
bare_annotations = {}
postponed_annotations = any(
    isinstance(s, ast.ImportFrom) and s.module == '__future__'
    and any(a.name == 'annotations' for a in s.names) for s in tree.body)
value_calls = {}
global_names = {}
global_value_calls = {}
# `(class, name)` for every `@property` getter defined by a decorator inside a class body,
# and the names of properties Core can NOT dispatch -- `x = property(getx)` at class
# level, where the getter is not syntactically a method of the class. The first list
# becomes `Program.properties`; the second keeps its attribute reads holed.
property_pairs, properties_unmodelled = [], set()
# `(class, mangled attribute)` for every class-level `NAME = object()`: a sentinel whose
# whole meaning is a fresh identity. The exporter allocates each as a fresh heap cell in
# the module-objects initialiser under `<classattr>Class.attr`.
class_attr_sentinels = []
class_declarations = []
# `lineno:col` of a decorated `def` in a class body -> why its decorators cannot be
# applied when the class body runs (Language Reference §8.7). Absent: they can.
decorator_refusals = {}
scope_nodes = {id(symbols): tree}
binding_counts = {}

def builtin_name(name, scopes):
    # A local assignment anywhere in a function hides the builtin. Global and
    # nonlocal resolution, enclosing closures and class scopes follow symtable,
    # rather than a file-wide name scan which would confuse unrelated functions.
    for scope in reversed(scopes):
        if scope.get_type() == 'class' and scope is not scopes[-1]:
            continue
        try:
            symbol = scope.lookup(name)
        except KeyError:
            continue
        if symbol.is_local() or symbol.is_parameter() or symbol.is_imported():
            return False
        if symbol.is_global() and scope is not scopes[0]:
            break
    try:
        symbol = scopes[0].lookup(name)
        if symbol.is_assigned() or symbol.is_imported() or symbol.is_namespace():
            return False
    except KeyError:
        pass
    return not any(isinstance(n, ast.ImportFrom) and any(a.name == '*' for a in n.names)
                   for n in ast.walk(tree))

def binding_ok(node):
    '''May `except E as N:` bind `N` to the value Core has -- the exception's CLASS NAME?

    Reference §8.4.1: the target is bound to the exception object and cleared at the end
    of the clause. Core's exception value is the class name (there is no payload), so the
    binding is exact for every use that only needs the class -- re-raising it, `raise ...
    from N`, `isinstance(N, T)`/`type(N)` (lowered on the name), passing it to an exception
    constructor (whose payload Core drops) -- and for attribute reads and `str`/`repr`,
    which the exporter turns into `exception:payload:*` holes. Any OTHER use would let a
    string stand in for an object -- `return N`, `x = N`, `N == y`, `f(N)` -- so the whole
    handler keeps its `control:TRY-handler-binding` hole.
    '''
    name = node.name
    module = ast.Module(body=node.body, type_ignores=[])
    parents = {}
    for parent in ast.walk(module):
        for child in ast.iter_child_nodes(parent):
            parents[id(child)] = parent
    payload_calls = ('isinstance', 'type', 'str', 'repr', 'format')
    for n in ast.walk(module):
        if not (isinstance(n, ast.Name) and n.id == name):
            continue
        if not isinstance(n.ctx, ast.Load):
            return False
        p = parents.get(id(n))
        if isinstance(p, ast.Raise) and (p.exc is n or p.cause is n):
            continue
        if isinstance(p, ast.Attribute) and p.value is n:
            continue
        if isinstance(p, ast.Call) and (n in p.args or any(k.value is n for k in p.keywords)):
            f = p.func
            if isinstance(f, ast.Name) and (f.id in payload_calls or f.id in exceptions):
                continue
        return False
    return True

def handler(node, scopes):
    result = {'binding': node.name}
    if node.type is None:
        return dict(result, kind='bare')
    types = node.type.elts if isinstance(node.type, ast.Tuple) else [node.type]
    # A type that is not a plain name (`socket.error`, `self.Error`, a call) is dynamic.
    if not all(isinstance(t, ast.Name) for t in types):
        return dict(result, kind='hole', label='control:TRY-handler-type')
    builtin_types = [t.id for t in types if t.id in exceptions]
    # Not a builtin: a class the corpus may define. The exporter resolves it against the
    # program's classes and their bases; an unknown name holes there, not here.
    corpus_types = [t.id for t in types if t.id not in exceptions]
    if not all(builtin_name(t, scopes) for t in builtin_types):
        return dict(result, kind='hole', label='control:TRY-handler-shadowed')
    accepted = sorted({name for name in represented
                       if any(issubclass(exceptions[name], exceptions[t]) for t in builtin_types)})
    return dict(result, kind='typed', accepted=accepted, builtinTypes=builtin_types,
                corpusTypes=corpus_types,
                bindingOk=node.name is not None and binding_ok(node))

# `nonlocal x` write support, via the exporter's existing local-boxing machinery.
#
# `Expr.closure` captures the enclosing environment BY VALUE, so a plain write can never
# reach the frame that owns the variable -- which is why `scope:nonlocal-write` is a hole.
# Capturing a `Val.ref` by value still shares the object behind it, so the fix is to box
# the variable in the scope that DEFINES it and read/write it through its box in both
# scopes. Core needs nothing new; `boxNew`/`field`/`setField` already do this.
#
# Two sets per function:
#   nonlocalUses    -- names THIS function declares `nonlocal`. Read/written through a
#                      box that the enclosing scope allocated; no prologue here, or it
#                      would rebind the name to a fresh box and destroy the alias.
#   nonlocalDefines -- names a DIRECTLY nested function declares `nonlocal` and this
#                      function binds. These get the box and the allocation prologue.
#
# `nonlocalDefines` is guarded: the name must be bound by a plain assignment at the top
# level of this function's body BEFORE the first nested `def`. The box has to exist when
# the closure captures it, and a binding inside an `if` or a loop does not dominate the
# capture. One level of nesting only. Anything else keeps the hole, which is why the
# guard is a set intersection rather than an assertion.
def nonlocal_boxes(node):
    if isinstance(node, ast.Lambda):
        return {'nonlocalUses': [], 'nonlocalDefines': []}
    defines = _nonlocal_defines(node)
    # A name is read/written through a box HERE only if the enclosing function actually
    # boxed it. Declaring `nonlocal n` is not enough: if the parent binds `n` inside an
    # `if`, no box dominates the capture, the parent leaves `n` a plain value, and
    # treating it as boxed here would read a field off an integer -- a wrong answer
    # where the hole was right. Checked against the parent, not assumed from the
    # declaration.
    parent = _parent_function.get(id(node))
    boxed_by_parent = _nonlocal_defines(parent) if parent is not None else set()
    uses = sorted({n for st in node.body for n in _direct_nonlocals(st)} & boxed_by_parent)
    return {'nonlocalUses': uses, 'nonlocalDefines': sorted(defines)}


# Names a DIRECTLY nested function declares `nonlocal` and that `node` binds by a plain
# assignment at the top level of its body BEFORE the first nested `def` -- so the box
# exists when the closure captures it. One level of nesting. Everything else keeps the
# hole.
def _nonlocal_defines(node):
    if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return set()
    wanted = set()
    for inner in ast.walk(node):
        if inner is node or not isinstance(inner, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for st in inner.body:
            wanted.update(_direct_nonlocals(st))
    bound = set()
    for st in node.body:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            break
        if isinstance(st, ast.Assign):
            for tgt in st.targets:
                for nm in ast.walk(tgt):
                    if isinstance(nm, ast.Name) and isinstance(nm.ctx, ast.Store):
                        bound.add(nm.id)
    own = {n for st in node.body for n in _direct_nonlocals(st)}
    return (wanted & bound) - own


# `nonlocal` statements in a statement subtree, not descending into nested functions --
# a nested function's `nonlocal` binds against ITS enclosing scope, not this one.
def _direct_nonlocals(st):
    out = set()
    stack = [st]
    while stack:
        x = stack.pop()
        if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            continue
        if isinstance(x, ast.Nonlocal):
            out.update(x.names)
        stack.extend(ast.iter_child_nodes(x))
    return out


# Parameter defaults, but only when EVERY default is a literal.
#
# Python evaluates a default once, when the `def` runs, and stores it on the function
# object. Core has no function-object state, so a default in general cannot be modelled
# and the definition holes (`call:python-defaults`). A literal is the case where that
# state is not needed: its value does not depend on when it is evaluated and evaluating
# it has nothing to observe, so binding it at call time and at definition time cannot be
# told apart.
#
# All-or-nothing on purpose. A function with one literal and one `Attribute` default
# (`math.inf`, `time.monotonic`) must still hole: emitting the literal half would give a
# function that binds some defaults and silently ignores others, which is a wrong answer
# rather than a missing one.
def literal_defaults(node, scopes):
    positional = list(zip([a.arg for a in [*node.args.posonlyargs, *node.args.args]]
                          [len(node.args.posonlyargs) + len(node.args.args)
                           - len(node.args.defaults):], node.args.defaults))
    keyword = [(a.arg, v) for a, v in zip(node.args.kwonlyargs, node.args.kw_defaults)
               if v is not None]
    defaults = positional + keyword
    if not defaults:
        return {'defaults': False, 'defaultValues': []}
    values = [(name, _default_value(d, scopes)) for name, d in defaults]
    if any(lit is None for _, lit in values):
        return {'defaults': True, 'defaultValues': []}
    return {'defaults': False, 'defaultValues': [[name, lit] for name, lit in values]}


# The on-disk literal for an `ast.Constant`, or None if it is not one we model.
def _default_value(node, scopes=()):
    lit = constant_literal(node)
    if lit is not None:
        return lit
    attr = class_attribute_default(node, scopes)
    if attr is not None:
        return attr
    dotted = dotted_name(node)
    if dotted is None:
        return None
    return {'k': 'dotted', 'v': dotted,
            'moduleBase': dotted.split('.')[0] in _imported_modules}


def constant_literal(node):
    # `-1` / `-2.5`: a unary minus on a numeric constant. Language Reference §8.7 --
    # defaults are evaluated once when the `def` executes -- so the value is the negated
    # constant, indistinguishable from a literal. `not True` and `-True` are excluded.
    if (isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub)
            and isinstance(node.operand, ast.Constant)
            and isinstance(node.operand.value, (int, float))
            and not isinstance(node.operand.value, bool)):
        return constant_literal(ast.Constant(value=-node.operand.value))
    if not isinstance(node, ast.Constant):
        return None
    v = node.value
    if v is None:
        return {'k': 'unit'}
    if isinstance(v, bool):
        return {'k': 'bool', 'v': v}
    if isinstance(v, int):
        return {'k': 'int', 'v': str(v)}
    if isinstance(v, str):
        return {'k': 'str', 'v': v}
    if isinstance(v, float):
        return {'k': 'float', 'v': str(struct.unpack('<Q', struct.pack('<d', v))[0])}
    return None


# `def pop(self, key, default=__marker)` inside `class Cache`, where `__marker = object()`
# is bound in the class body. The default's value is that class attribute -- bound once
# when the class body runs and the same object at every later lookup, so it is
# time-invariant the way a literal is; but it lives on the heap, so Core resolves it in
# `applyFunc`, not `bindParams`. Recorded as (class, mangled attribute) so the reader and
# the writer of the globals-frame key agree. Only a bare name that symtable says is
# ASSIGNED in the enclosing class scope qualifies; a name read from further out is not a
# class attribute and falls through to the ordinary (hole) path.
def class_attribute_default(node, scopes):
    if not (isinstance(node, ast.Name) and scopes and scopes[-1].get_type() == 'class'):
        return None
    cls = scopes[-1]
    # `symtable` has ALREADY applied the private-name rule inside a class scope: the
    # symbol for `__marker` in `class Cache` is `_Cache__marker`, and looking up the
    # source spelling raises `KeyError`. Look up the mangled name -- which is also the
    # attribute name the module initialiser writes, so the two cannot disagree.
    mangled = mangle(node.id, cls.get_name())
    try:
        sym = cls.lookup(mangled)
    except KeyError:
        return None
    if not (sym.is_assigned() and sym.is_local()):
        return None
    return {'k': 'classAttr', 'cls': cls.get_name(), 'attr': mangled}


# CPython's private-name rule, exactly: two or more leading underscores and at most one
# trailing one, mangled to `_<Class><name>` with the class's own leading underscores
# stripped. Mirrors the exporter's Scala `mangleName`.
def mangle(name, cls):
    if name.startswith('__') and not name.endswith('__'):
        bare = cls.lstrip('_')
        return name if not bare else '_' + bare + name
    return name


# A dotted name used as a default -- `keys.hashkey`, `Cache.__getitem__`. The VALUE is a
# function object, which is time-invariant in the same way a literal is: `def f(k=g)`
# stores `g` itself, and `g` is the same object whenever it is looked up. Only the source
# text is recorded here; resolving it to a CPG full name is the exporter's job, and it
# refuses unless exactly one method matches.
def dotted_name(node):
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if not isinstance(node, ast.Name) or not parts:
        return None
    parts.append(node.id)
    return '.'.join(reversed(parts))


# A comprehension target on Python >= 3.12: local to the comprehension, assigned.
class _CompSymbol:
    def __init__(self, name):
        self.name = name
    def get_name(self):
        return self.name
    def is_local(self):
        return True
    def is_assigned(self):
        return True
    def is_referenced(self):
        return True
    def is_parameter(self):
        return False
    def is_imported(self):
        return False
    def is_global(self):
        return False
    def is_declared_global(self):
        return False
    def is_nonlocal(self):
        return False
    def is_free(self):
        return False
    def is_namespace(self):
        return False
    def is_annotated(self):
        return False


# The scope of a list, set or dict comprehension on Python >= 3.12.
#
# PEP 709 inlines these into the enclosing function, so `symtable` no longer has a
# child table for them -- `inner_scope` found none and refused the file as ambiguous.
# The language did not change: the targets are still bound only inside the
# comprehension and everything else resolves in the enclosing scope. This table says
# exactly that, and delegates the rest (including `get_children`, where a lambda or
# generator expression inside the comprehension now lives) to the enclosing table.
# Generator expressions keep their own table and never come here.
class _InlinedComprehension:
    def __init__(self, kind, node, parent):
        self.kind, self.node, self.parent = kind, node, parent
        self.symbols = {n.id: _CompSymbol(n.id) for g in node.generators
                        for n in ast.walk(g.target) if isinstance(n, ast.Name)}
    def get_type(self):
        return 'function'
    def get_name(self):
        return self.kind
    def get_lineno(self):
        return self.node.lineno
    def is_nested(self):
        return True
    def get_children(self):
        return self.parent.get_children()
    def get_identifiers(self):
        return list(self.symbols)
    def get_symbols(self):
        return list(self.symbols.values())
    def lookup(self, name):
        return self.symbols.get(name) or self.parent.lookup(name)


def comprehension_scope(node, kind, scopes):
    if sys.version_info >= (3, 12) and not isinstance(node, ast.GeneratorExp):
        scope = _InlinedComprehension(kind, node, scopes[-1])
        scope_nodes[id(scope)] = node
        return scopes + [scope]
    return inner_scope(node, kind, scopes)


def inner_scope(node, name, scopes):
    children = [s for s in scopes[-1].get_children()
                if s.get_name() == name and s.get_lineno() == scope_lines.get(id(node), node.lineno)]
    if len(children) != 1:
        raise ValueError('ambiguous Python lexical scope')
    scope_nodes[id(children[0])] = node
    return scopes + children


def scope_binding_counts(node):
    if id(node) in binding_counts:
        return binding_counts[id(node)]
    counts, pending = {}, list(getattr(node, 'body', []))
    def add(name):
        counts[name] = counts.get(name, 0) + 1
    if isinstance(node, ast.Module):
        # A nested function can rebind a module class through `global`. Treat a
        # statically visible write as unstable even when this sampling path has
        # not called the writer yet; allocation currently records a class identity.
        for function in ast.walk(node):
            if not isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            globals_, writes, body = set(), set(), list(function.body)
            while body:
                item = body.pop()
                if isinstance(item, ast.Global):
                    globals_.update(item.names)
                if isinstance(item, ast.Name) and isinstance(item.ctx, (ast.Store, ast.Del)):
                    writes.add(item.id)
                if (hasattr(ast, 'MatchAs') and isinstance(item, (ast.MatchAs, ast.MatchStar))
                        and item.name):
                    writes.add(item.name)
                if hasattr(ast, 'MatchMapping') and isinstance(item, ast.MatchMapping) and item.rest:
                    writes.add(item.rest)
                if isinstance(item, ast.ExceptHandler) and item.name:
                    writes.add(item.name)
                if isinstance(item, (ast.Import, ast.ImportFrom)):
                    writes.update(alias.asname or alias.name.split('.')[0]
                                  for alias in item.names)
                if isinstance(item, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    writes.add(item.name)
                    continue
                if isinstance(item, ast.Lambda):
                    continue
                body.extend(ast.iter_child_nodes(item))
            for name in globals_ & writes:
                add(name)
    while pending:
        child = pending.pop()
        if isinstance(child, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            add(child.name)
            continue
        if isinstance(child, ast.Lambda):
            continue
        if isinstance(child, ast.Name) and isinstance(child.ctx, (ast.Store, ast.Del)):
            add(child.id)
        if isinstance(child, (ast.Import, ast.ImportFrom)):
            for alias in child.names:
                add(alias.asname or (alias.name.split('.')[0] if isinstance(child, ast.Import)
                                     else alias.name))
        if isinstance(child, ast.ExceptHandler) and child.name:
            add(child.name)
        if (hasattr(ast, 'MatchAs') and isinstance(child, (ast.MatchAs, ast.MatchStar))
                and child.name):
            add(child.name)
        if hasattr(ast, 'MatchMapping') and isinstance(child, ast.MatchMapping) and child.rest:
            add(child.rest)
        if isinstance(child, ast.AnnAssign) and child.value is None:
            continue
        pending.extend(ast.iter_child_nodes(child))
    binding_counts[id(node)] = counts
    return counts


def declared_base(spelling, scopes, skip_enclosing_classes=False):
    if spelling is None:
        return None
    root, *tail = spelling.split('.')
    for index in range(len(scopes) - 1, -1, -1):
        scope = scopes[index]
        if skip_enclosing_classes and scope.get_type() == 'class' and index < len(scopes) - 1:
            continue
        try:
            symbol = scope.lookup(root)
        except KeyError:
            continue
        if symbol.is_global() and index:
            continue
        if symbol.is_imported() or symbol.is_parameter():
            return None
        if symbol.is_local():
            source = scope_nodes.get(id(scope))
            if source is None or scope_binding_counts(source).get(root) != 1:
                return None
            owner = '.'.join([s.get_name() for s in scopes[1:index + 1]] + [root])
            if sum(item['name'] == owner for item in class_declarations) != 1:
                return None
            return '.'.join([owner] + tail)
    return None


def runtime_callable_name(node, scopes):
    # A frontend target is only a type-recovery hint. A local callback, parameter
    # or closure cell must be read at the call site, even when its spelling also
    # names a method elsewhere in the program. Class scopes do not enclose methods.
    if not isinstance(node.func, ast.Name) or scopes[-1].get_type() != 'function':
        return None
    name = node.func.id
    classes = [scope for scope in scopes if scope.get_type() == 'class']
    symbol_name = mangle(name, classes[-1].get_name()) if classes else name
    try:
        symbol = scopes[-1].lookup(symbol_name)
    except KeyError:
        return None
    if not (symbol.is_local() or symbol.is_free() or symbol.is_nonlocal()):
        return None
    # A unique lexical class declaration still uses the allocation path, which
    # carries class metadata. A parameter or reassignment of that name does not.
    if declared_base(name, scopes, skip_enclosing_classes=True) is not None:
        return None
    return name


def module_binding_name(name, scopes):
    # The defining module owns a global binding. A function's local/free names
    # remain in its activation/capture environment, including class-private names.
    classes = [scope for scope in scopes if scope.get_type() == 'class']
    symbol_name = mangle(name, classes[-1].get_name()) if classes else name
    try:
        symbol = scopes[-1].lookup(symbol_name)
    except KeyError:
        return None
    if scopes[-1].get_type() != 'module' and not symbol.is_global():
        return None
    if name in vars(builtins) and builtin_name(symbol_name, scopes):
        return None
    return symbol_name

def generator_metadata(node, scopes):
    pending = [node.body] if isinstance(node, ast.Lambda) else list(node.body)
    found = False
    while pending:
        child = pending.pop()
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            continue
        if isinstance(child, (ast.Yield, ast.YieldFrom)):
            found = True
        pending.extend(ast.iter_child_nodes(child))
    if not found:
        return None
    scope = inner_scope(node, 'lambda' if isinstance(node, ast.Lambda) else node.name, scopes)[-1]
    symbols = scope.get_symbols()
    return {'locals': sorted(s.get_name() for s in symbols if s.is_local() or s.is_free()),
            'captures': sorted(s.get_name() for s in symbols if s.is_free()),
            'parameters': sorted(s.get_name() for s in symbols if s.is_parameter()),
            'async': isinstance(node, ast.AsyncFunctionDef)}

def class_metadata(node, scopes):
    # Record the namespace before resolving any bases. Attribute membership matters
    # even when its value is unknown: an opaque derived member shadows a base getter.
    path = '.'.join([s.get_name() for s in scopes[1:]] + [node.name])
    attrs, counts = {}, {}
    slot_names = None
    barrier = None
    if node.decorator_list or node.keywords:
        barrier = 'class-definition:decorator-or-metaclass'
    source_scope = scope_nodes.get(id(scopes[-1]))
    if source_scope is None or scope_binding_counts(source_scope).get(node.name) != 1:
        barrier = 'class-definition:rebound-class-name'
    nested = inner_scope(node, node.name, scopes)

    def attribute(name, kind, value):
        key = mangle(name, node.name)
        counts[key] = counts.get(key, 0) + 1
        attrs[key] = {'name': key, 'kind': kind, 'value': value}

    for statement in node.body:
        if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef)):
            decorators = statement.decorator_list
            if not decorators:
                kind = 'method'
            elif (len(decorators) == 1 and isinstance(decorators[0], ast.Name)
                  and decorators[0].id in ('staticmethod', 'classmethod', 'property')
                  and builtin_name(decorators[0].id, nested)):
                kind = 'property' if decorators[0].id == 'property' else 'method'
            else:
                # Bound when the class body runs to the decorators' result (Language
                # Reference §8.7). The exporter decides whether every decorator is the
                # program's own; `decorator_refusals` names the shapes it cannot apply.
                kind = 'decorated'
            attribute(statement.name, kind, path + '.' + statement.name
                      if kind != 'opaque' else 'class-attribute:decorator')
            if (statement.name.startswith('__') and statement.name.endswith('__')
                    and decorators and statement.name != '__init__'):
                barrier = 'class-definition:special-method-descriptor'
            # `__getattribute__` intercepts every read, so the namespace is unusable
            # without its model. `__getattr__` runs only after an ordinary lookup MISSES
            # (Language Reference 3.3.2), so it is a plain method here and Core reports
            # the miss itself as the gap (`field:<name>:__getattr__-hook`).
            if statement.name == '__getattribute__':
                barrier = 'class-definition:custom-attribute-hook'
            if statement.name in ('__init_subclass__', '__set_name__'):
                barrier = 'class-definition:custom-class-hook'
        elif isinstance(statement, ast.ClassDef):
            attribute(statement.name, 'opaque', 'class-attribute:nested-class')
        elif isinstance(statement, (ast.Assign, ast.AnnAssign)):
            targets = statement.targets if isinstance(statement, ast.Assign) else [statement.target]
            value = statement.value
            if value is None:  # a bare annotation does not bind the class attribute
                continue
            if any(not isinstance(target, ast.Name) for target in targets):
                barrier = 'class-definition:dynamic-assignment'
                continue
            sentinel = (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
                        and value.func.id == 'object' and not value.args and not value.keywords
                        and builtin_name('object', nested))
            for target in targets:
                if target.id == '__slots__':
                    # Only immutable source spelling is recovered here. Executing
                    # an arbitrary iterable during class creation needs its model.
                    try:
                        literal = ast.literal_eval(value)
                    except (ValueError, TypeError, SyntaxError, MemoryError, RecursionError):
                        literal = None
                    raw = [literal] if isinstance(literal, str) else literal
                    if (not isinstance(raw, (list, tuple))
                            or any(not isinstance(name, str) or not name.isidentifier()
                                   for name in raw)):
                        barrier = 'class-definition:dynamic-slot-layout'
                    elif slot_names is not None:
                        barrier = 'class-definition:redefined-slot-layout'
                    else:
                        slot_names = [mangle(name, node.name) for name in raw]
                        if len(set(slot_names)) != len(slot_names):
                            barrier = 'class-definition:duplicate-slot-name'
                attribute(target.id, 'stored' if sentinel else 'opaque',
                          path + '.' + mangle(target.id, node.name) if sentinel
                          else 'class-attribute:unmodeled-value')
        elif isinstance(statement, ast.Pass):
            continue
        elif (isinstance(statement, ast.Expr) and isinstance(statement.value, ast.Constant)
              and isinstance(statement.value.value, str)):
            continue
        else:
            barrier = 'class-definition:dynamic-body'
    # Decorators in a class body are applied when the body runs. The exporter lowers
    # that application at the class statement of a MODULE-level class, reading the
    # decorator expressions in the module's scope; so a decorator that reads a name the
    # class body itself binds (or the class's own name, which is bound only after the
    # body), a nested class, a scoped or suspending expression, or a member bound twice
    # is refused by name rather than evaluated in the wrong scope.
    shaped = (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
              ast.NamedExpr, ast.Await, ast.Yield, ast.YieldFrom)
    for statement in node.body:
        if (not isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef))
                or attrs.get(mangle(statement.name, node.name), {}).get('kind') != 'decorated'):
            continue
        reason = None
        if len(scopes) != 1:
            reason = 'decorator:class-body:nested-class'
        elif counts.get(mangle(statement.name, node.name), 0) > 1:
            reason = 'decorator:class-body:redefined-member'
        else:
            for decorator in statement.decorator_list:
                for part in ast.walk(decorator):
                    if isinstance(part, shaped):
                        reason = 'decorator:class-body:expression-shape'
                    elif isinstance(part, ast.Name):
                        try:
                            local = nested[-1].lookup(mangle(part.id, node.name)).is_local()
                        except KeyError:
                            local = False
                        if local or part.id == node.name:
                            reason = reason or 'decorator:class-body:class-local-name'
        if reason is not None:
            decorator_refusals[f'{statement.lineno}:{statement.col_offset + 1}'] = reason
    if slot_names is not None:
        for name in dict.fromkeys(slot_names):
            if name in attrs:
                barrier = 'class-definition:slot-member-conflict'
            elif name in ('__dict__', '__weakref__'):
                attrs[name] = {'name': name, 'kind': 'opaque',
                               'value': 'class-attribute:slot-layout-descriptor'}
            else:
                attrs[name] = {'name': name, 'kind': 'slot', 'value': path + '.' + name}
    for name, count in counts.items():
        if count > 1:
            attrs[name] = {'name': name, 'kind': 'opaque',
                           'value': 'class-attribute:redefined-member'}
    bases = []
    for base in node.bases:
        spelling = base.id if isinstance(base, ast.Name) else dotted_name(base)
        bases.append({'name': spelling,
                      'resolvedName': declared_base(spelling, scopes),
                      'builtinObject': spelling == 'object' and builtin_name('object', scopes),
                      'imported': imported_base(spelling, scopes) if spelling else None})
    return {'name': path, 'shortName': node.name, 'bases': bases,
            'slots': slot_names,
            'attributes': list(attrs.values()), 'definitionBarrier': barrier,
            'inheritanceBarrier': ('class-hierarchy:local-base-captures'
                if node.bases and any(s.get_type() == 'function' for s in scopes) else None)}


def visit(node, scopes):
    if isinstance(node, ast.ClassDef):
        class_declarations.append(class_metadata(node, scopes))
        for st in node.body:
            if (isinstance(st, ast.Assign) and len(st.targets) == 1
                    and isinstance(st.targets[0], ast.Name)
                    and isinstance(st.value, ast.Call)
                    and isinstance(st.value.func, ast.Name) and st.value.func.id == 'object'
                    and not st.value.args and not st.value.keywords
                    and builtin_name('object', scopes)):
                class_attr_sentinels.append(
                    {'cls': node.name, 'owner': class_declarations[-1]['name'],
                     'attr': mangle(st.targets[0].id, node.name)})
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        # `@staticmethod` is not an arbitrary decorator: its entire meaning is "bind no
        # receiver", which is exactly what `isMethod: False` already says to Core. So a
        # method whose ONLY decorator is an unshadowed `staticmethod` is reported as a
        # plain function rather than refused as unmodelled binding -- the decorator has
        # no residue left to model. Any other decorator, or `staticmethod` alongside
        # one, still holes: `@property` and friends change what an attribute access
        # MEANS, and that is descriptor behaviour Core does not have.
        decorators = getattr(node, 'decorator_list', [])
        static_method = (len(decorators) == 1 and isinstance(decorators[0], ast.Name)
                         and decorators[0].id == 'staticmethod'
                         and builtin_name('staticmethod', scopes))
        # A sole `@property` is likewise a binding directive with no residue: the getter
        # is an ordinary method of its class (receiver under `self`), and the ONLY thing
        # the decorator changes is that an attribute READ calls it. Core now does that
        # dispatch itself from `Program.properties`, so the definition translates as a
        # method and the pair is recorded. Any other decorator, or `property` stacked
        # with one (a setter, `functools.cached_property`), still holes.
        sole_property = (len(decorators) == 1 and isinstance(decorators[0], ast.Name)
                         and decorators[0].id == 'property'
                         and builtin_name('property', scopes)
                         and scopes[-1].get_type() == 'class')
        # `@classmethod` is the other binding directive with no residue: its entire
        # meaning is "the receiver is the class". Core passes the class as the first
        # positional and the parameter that receives it (usually `cls`) is KEPT in the
        # signature rather than stripped like `self`. Only meaningful inside a class --
        # a module-level `@classmethod` is a decorator like any other and still holes.
        class_method = (len(decorators) == 1 and isinstance(decorators[0], ast.Name)
                        and decorators[0].id == 'classmethod'
                        and builtin_name('classmethod', scopes)
                        and scopes[-1].get_type() == 'class')
        parameters = [a.arg for a in [*node.args.posonlyargs, *node.args.args,
            *([node.args.vararg] if node.args.vararg else []), *node.args.kwonlyargs,
            *([node.args.kwarg] if node.args.kwarg else [])]]
        class_scopes = [scope for scope in scopes if scope.get_type() == 'class']
        # The decorators by dotted source name (`@f(args)` -> `f`, `@t.overload` ->
        # `t.overload`; anything else `<expr>`), so the exporter can tell a decorator the
        # program defines from an external one and label the gap by name.
        def _decorator_root(d):
            if isinstance(d, ast.Call):
                d = d.func
            if isinstance(d, ast.Name):
                return d.id
            return dotted_name(d) or '<expr>'
        decorator_names = [_decorator_root(d) for d in decorators]
        # `@overload` (typing / typing_extensions, bare or through a module alias): the
        # decorated definition exists for the type checker only. At run time
        # `typing.overload` returns a dummy that RAISES `NotImplementedError` when
        # called, and the real definition that follows rebinds the name
        # (https://docs.python.org/3/library/typing.html#typing.overload). So the stub
        # is a function that always raises -- a complete, hole-free translation -- and
        # its defaults (`...`) never bind because the dummy takes `*args, **kwds`.
        def _is_imported_name(name):
            try:
                return scopes[0].lookup(name).is_imported()
            except KeyError:
                return False
        overload_stub = (len(decorators) == 1 and decorator_names[0].split('.')[-1] == 'overload'
                         and (('.' in decorator_names[0]
                               and decorator_names[0].split('.')[0] in _imported_modules)
                              or ('.' not in decorator_names[0]
                                  and _is_imported_name('overload'))))
        # A `@property` getter is reached by attribute ACCESS, not by a call. Core has
        # no descriptor protocol, so `c.currsize` lowers to a plain field read of a
        # field that does not exist -- and a missing field on an ordinary object
        # evaluates to `unit` SILENTLY. Recording the names lets the exporter hole the
        # access instead of computing with `unit`.
        if any(isinstance(d, ast.Name) and d.id == 'property' for d in decorators):
            properties.add(node.name)
            if sole_property:
                property_pairs.append([scopes[-1].get_name(), node.name])
            else:
                # `@property` with company -- a setter stack, or a non-builtin
                # `property` -- is not a plain getter and cannot be dispatched to.
                properties_unmodelled.add(node.name)
        signatures[f'{node.lineno}:{node.col_offset + 1}'] = {
            'name': 'lambda' if isinstance(node, ast.Lambda) else node.name,
            'defaults': bool(node.args.defaults or any(v is not None for v in node.args.kw_defaults)),
            'positional_only': bool(node.args.posonlyargs),
            'keyword_only': bool(node.args.kwonlyargs),
            'firstPositional': next((a.arg for a in [*node.args.posonlyargs, *node.args.args]), None),
            'decorated': (bool(getattr(node, 'decorator_list', []))
                          and not static_method and not sole_property and not class_method),
            'isMethod': scopes[-1].get_type() == 'class' and not static_method,
            'staticMethod': static_method,
            'property': sole_property,
            'classMethod': class_method,
            'decoratorNames': decorator_names,
            'decoratorRefusal': decorator_refusals.get(f'{node.lineno}:{node.col_offset + 1}'),
            'generator': generator_metadata(node, scopes),
            'overloadStub': overload_stub,
            # An instance method whose only parameters after `self` are collectors:
            # `def f(self, *args, **kwargs)`. Informational -- the exporter binds it
            # through `receiverName` -- and asserted by tests/test_python_receivers.py.
            'receiverThenCollectors': (scopes[-1].get_type() == 'class' and not static_method
                and not class_method
                and len(node.args.posonlyargs) + len(node.args.args) == 1
                and next(a.arg for a in [*node.args.posonlyargs, *node.args.args]) == 'self'
                and not node.args.kwonlyargs
                and bool(node.args.vararg or node.args.kwarg)),
            'privateParameters': bool(class_scopes and class_scopes[-1].get_name().lstrip('_')
                and any(name.startswith('__') and not name.endswith('__') for name in parameters)),
            'parameters': parameters,
            'positionalOnly': [a.arg for a in node.args.posonlyargs],
            'keywordOnly': [a.arg for a in node.args.kwonlyargs],
            'required': [a.arg for a in [*node.args.posonlyargs, *node.args.args]
                [:len(node.args.posonlyargs) + len(node.args.args) - len(node.args.defaults)]] +
                [a.arg for a, v in zip(node.args.kwonlyargs, node.args.kw_defaults) if v is None],
            **literal_defaults(node, scopes),
            **nonlocal_boxes(node)}
        # Defaults and decorators belong to the defining scope. The function's
        # parameters and local assignments only shadow names inside its body.
        for value in [*node.args.defaults, *node.args.kw_defaults,
                      *getattr(node, 'decorator_list', [])]:
            if value is not None:
                visit(value, scopes)
        for arg in [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs,
                    node.args.vararg, node.args.kwarg]:
            if arg is not None and arg.annotation is not None:
                visit(arg.annotation, scopes)
        if getattr(node, 'returns', None) is not None:
            visit(node.returns, scopes)
        nested = inner_scope(node, 'lambda' if isinstance(node, ast.Lambda) else node.name, scopes)
        for child in [node.body] if isinstance(node, ast.Lambda) else node.body:
            visit(child, nested)
        return
    if isinstance(node, ast.ClassDef):
        for value in [*node.bases, *node.decorator_list, *(k.value for k in node.keywords)]:
            visit(value, scopes)
        nested = inner_scope(node, node.name, scopes)
        for child in node.body:
            visit(child, nested)
        return
    if isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
        # Only the outermost iterable is evaluated outside the comprehension.
        visit(node.generators[0].iter, scopes)
        kind = {ast.ListComp: 'listcomp', ast.SetComp: 'setcomp',
                ast.DictComp: 'dictcomp', ast.GeneratorExp: 'genexpr'}[type(node)]
        nested = comprehension_scope(node, kind, scopes)
        if isinstance(node, ast.GeneratorExp):
            local_symbols = nested[-1].get_symbols()
            metadata = {
                'locals': sorted(s.get_name() for s in local_symbols if s.is_local()),
                'captures': sorted(s.get_name() for s in local_symbols if s.is_free()),
                'parameters': ['<genexpr-iterator>'],
                'async': any(g.is_async for g in node.generators)
                         or any(isinstance(n, ast.Await) for n in ast.walk(node))}
            # Joern starts an unparenthesized call argument at the element, while
            # CPython includes the call's opening parenthesis. Record both anchors;
            # ambiguous anchors are refused instead of borrowing another scope.
            for anchor in {(node.lineno, node.col_offset + 1),
                           (node.elt.lineno, node.elt.col_offset + 1)}:
                key = '%d:%d' % anchor
                genexpressions[key] = None if key in genexpressions else metadata
        for index, generator in enumerate(node.generators):
            if index:
                visit(generator.iter, nested)
            visit(generator.target, nested)
            for condition in generator.ifs:
                visit(condition, nested)
        for value in [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]:
            visit(value, nested)
        return
    if (isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
            and node.id in represented and builtin_name(node.id, scopes)):
        class_refs[f'{node.lineno}:{node.col_offset + 1}'] = node.id
    if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
        name = module_binding_name(node.id, scopes)
        if name is not None:
            global_names[f'{node.lineno}:{node.col_offset + 1}'] = name
    if isinstance(node, ast.Call):
        callable_name = runtime_callable_name(node, scopes)
        if callable_name is not None:
            value_calls[f'{node.lineno}:{node.col_offset + 1}'] = callable_name
        elif (isinstance(node.func, ast.Name) and
              declared_base(node.func.id, scopes, skip_enclosing_classes=True) is None):
            # A stable lexical class still uses Core's allocation operation.
            # General class-valued callees need a separate interpreter extension.
            name = module_binding_name(node.func.id, scopes)
            if name is not None:
                global_value_calls[f'{node.lineno}:{node.col_offset + 1}'] = name
    if (isinstance(node, ast.Assign) and scopes[-1].get_type() == 'class'
            and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name)
            and node.value.func.id == 'property'):
        for tgt in node.targets:
            if isinstance(tgt, ast.Name):
                properties_unmodelled.add(tgt.id)
    if isinstance(node, ast.Raise):
        value = node.exc
        # `from None` is the idiom for SUPPRESSING chaining, and suppressing something
        # Core does not represent is a no-op. `None` is a constant, so evaluating it
        # cannot raise or have an effect -- which is what makes dropping it sound here
        # and not for a general cause expression, where CPython evaluates the cause
        # after the exception and propagates anything it raises.
        suppressed_cause = (isinstance(node.cause, ast.Constant)
                            and node.cause.value is None
                            and not reads_exception_chain)
        if node.cause is not None and not suppressed_cause:
            info = {'kind': 'hole', 'label': 'op:raise-cause'}
        elif value is None:
            info = {'kind': 'hole', 'label': 'op:raise-bare'}
        elif (isinstance(value, ast.Name) and value.id in represented
              and builtin_name(value.id, scopes)):
            info = {'kind': 'class', 'name': value.id}
        elif (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
              and value.func.id in represented and builtin_name(value.func.id, scopes)):
            info = {'kind': 'constructor', 'name': value.func.id}
        elif isinstance(value, (ast.Constant, ast.List, ast.Tuple, ast.Dict, ast.Set, ast.JoinedStr)):
            info = {'kind': 'invalid-value'}
        # `raise MyErr` / `raise MyErr(args)` for a name that is not a builtin: the exporter
        # decides whether it is one of the corpus's exception classes.
        elif isinstance(value, ast.Name) and value.id not in exceptions:
            info = {'kind': 'name', 'name': value.id}
        elif (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
              and value.func.id not in exceptions):
            info = {'kind': 'name-call', 'name': value.func.id}
        else:
            info = {'kind': 'dynamic'}
        raises[f'{node.lineno}:{node.col_offset + 1}'] = info
    if isinstance(node, ast.AnnAssign) and node.value is None:
        target = node.target
        kind = ('name' if isinstance(target, ast.Name) else
                'attribute' if isinstance(target, ast.Attribute) else
                'subscript' if isinstance(target, ast.Subscript) else 'other')
        if scopes[-1].get_type() == 'function' or postponed_annotations:
            annotation = 'unevaluated'
        elif (isinstance(node.annotation, ast.Constant)
              or (isinstance(node.annotation, ast.Name)
                  and hasattr(builtins, node.annotation.id)
                  and builtin_name(node.annotation.id, scopes))):
            # Loading a constant or an unshadowed builtin cannot raise or write.
            annotation = 'inert'
        else:
            annotation = 'evaluated'
        # The name lets the exporter refuse a different node that shares the anchor
        # (the frontend's synthetic `int = __builtins__.int` sits at 1:1 too).
        name = (target.id if kind == 'name' else
                target.attr if kind == 'attribute' else None)
        bare_annotations[f'{node.lineno}:{node.col_offset + 1}'] = {
            'target': kind, 'name': name, 'annotation': annotation}
    if isinstance(node, (ast.Try, getattr(ast, 'TryStar', ast.Try))):
        tries[f'{node.lineno}:{node.col_offset + 1}'] = {
            'star': type(node).__name__ == 'TryStar',
            'handlers': [handler(h, scopes) for h in node.handlers],
            'else': bool(node.orelse), 'finally': bool(node.finalbody)}
    for child in ast.iter_child_nodes(node):
        visit(child, scopes)

visit(tree, [symbols])
print(json.dumps({'tries': tries, 'raises': raises, 'class_refs': class_refs,
                  'bareAnnotations': bare_annotations,
                  'signatures': signatures,
                  'genexpressions': genexpressions,
                  'value_calls': value_calls,
                  'global_names': global_names,
                  'global_value_calls': global_value_calls,
                  'exceptions': sorted(represented),
                  'properties': sorted(properties),
                  'propertyPairs': sorted(property_pairs),
                  'propertiesUnmodelled': sorted(properties_unmodelled),
                  'classAttrSentinels': class_attr_sentinels,
                  'classDeclarations': class_declarations,
                  'exceptionBases': exception_bases, 'represented': represented},
                 sort_keys=True))
"""
  val pythonHandlerCache = collection.mutable.Map.empty[String, Option[ujson.Value]]
  // The sidecar parses PYTHON source with CPython's `ast`. Several of its callers
  // (`pythonSourceInfo`, `pythonSignatureInfo`, the corpus-exception test in `raise`)
  // are reached from every language, and on a Java corpus each file was handed to the
  // parser, failed with `SyntaxError`, and logged a WARNING that the file's "builtin/
  // class/global metadata is ABSENT" -- a Python-only notion reported as a defect of a
  // Java export. A non-Python file has no such metadata to lose: answer `None` before
  // spawning anything. (The result is byte-identical: the parse never succeeded.)
  def pythonHandlers(file: String): Option[ujson.Value] =
    if (!file.toLowerCase.endsWith(".py") && !file.toLowerCase.endsWith(".pyi")) None else
    pythonHandlerCache.getOrElseUpdate(file, fileText(file).flatMap { source =>
      val python = sys.env.getOrElse("AUTOFORM_PYTHON", "python3")
      try {
        val output = os.proc(python, "-I", "-S", "-c", pythonHandlerDecoder)
          .call(stdin = source, timeout = 30000, stderr = os.Pipe).out.text()
        Some(ujson.read(output))
      } catch {
        // Without this metadata every builtin reference, class attribute and global in
        // the file is translated by the exporter's own guesswork, and the AST differs
        // from one host to the next (Python 3.12's PEP 709 did exactly that, silently,
        // until the decoder learned inlined comprehensions). Degrade, but say so: the
        // line lands in export.log, which the pipeline keeps.
        case scala.util.control.NonFatal(e) =>
          val why = e match {
            case f: os.SubprocessException =>
              f.result.err.text().linesIterator.filter(_.nonEmpty).toSeq.lastOption.getOrElse(f.getMessage)
            case other => other.toString
          }
          System.err.println(s"export_ast: WARNING python handler sidecar failed for $file " +
            s"under $python: $why -- builtin/class/global metadata for this file is ABSENT")
          None
      }
    })

  /** How many `*`s immediately precede this parameter's name in the source.
    *
    * Python only. `*args`/`**kwargs` is a Python calling convention; in C and C++ a `*`
    * before a parameter name is a POINTER, and reading it as a splat would be a
    * mistranslation rather than a hole. Worse, the source-read below is a hard error by
    * design, so running this on C++ aborted the whole export -- every non-Python corpus
    * (V8, Linux) stopped exporting the moment the varargs work merged. Gate first, fail
    * loudly second. */
  def paramStars(p: MethodParameterIn, file: String): Int =
    if (!file.toLowerCase.endsWith(".py")) 0 else
    (for {
       off <- p.offset
       txt <- fileText(file)
       if off <= txt.length
     } yield {
       var i = off - 1
       var n = 0
       while (i >= 0 && txt.charAt(i) == '*') { n += 1; i -= 1 }
       n
     }).getOrElse {
       sys.error(s"export_ast: cannot read source for $file (root='$srcRoot') to decide "
               + s"whether parameter '${p.name}' is `*args` or `**kwargs`. Run the "
               + "exporter against the tree the CPG was built from.")
     }

/** `++`/`--`, and which way they go. In *statement* position all four are `x = x ± 1`
    * and nothing distinguishes prefix from postfix — the value is discarded. In
    * *expression* position they differ and neither is expressible, so `callExpr` holes
    * them under a `:value` label. Keeping the two positions apart is the whole point:
    * `for (i = 0; i < n; i++)` is translatable, `a[i++]` is not. */
  val incrOps = Map(
    "<operator>.preIncrement" -> "+", "<operator>.postIncrement" -> "+",
    "<operator>.preDecrement" -> "-", "<operator>.postDecrement" -> "-"
  )

  val skip = ujson.Obj("k" -> "skip")

  /** Kernel synchronization names are explicit effect holes. Sequential execution
    * does not establish their effects, ordering or argument evaluation. In particular
    * local_irq_save writes caller state. Never erase these operations as no-ops. */
  var metaElided: Int = 0
  var useElided: Int = 0
  // `006-reduce-remaining-holes`, Story 3: counter for `freshExprVTemp`'s
  // never-collides synthetic name (a postfix increment/decrement used as a value).
  var exprVTempCounter: Int = 0
  /** Kernel declaration macros that emit METADATA, not code.
    *
    * `MODULE_LICENSE("GPL")` writes a string into an ELF section read by the module
    * loader; it compiles to no instructions and no function can observe it. Joern parses
    * C without running the preprocessor, so these arrive as `CASTProblemDeclaration`
    * nodes and became `stmt:UNKNOWN` holes -- and because they sit at file scope, each one
    * made its module initialiser unanalysable. On Linux `lib/` that is ~300 holes for
    * declarations with no runtime semantics at all.
    *
    * Same argument as eliding an uncontended lock in a sequential semantics: `Stmt.skip`
    * is the exact translation, not an approximation of one.
    *
    * `module_param` is deliberately NOT here. It binds a variable from the module command
    * line at load time, which is an assignment the program can observe -- eliding it would
    * be a claim about a value, not about metadata. */
  val kernelMetaMacros: Set[String] = Set(
    "MODULE_LICENSE", "MODULE_AUTHOR", "MODULE_DESCRIPTION", "MODULE_VERSION",
    "MODULE_ALIAS", "MODULE_PARM_DESC", "MODULE_FIRMWARE", "MODULE_DEVICE_TABLE",
    "MODULE_SOFTDEP", "MODULE_INFO", "MODULE_IMPORT_NS",
    "EXPORT_SYMBOL", "EXPORT_SYMBOL_GPL", "EXPORT_SYMBOL_NS", "EXPORT_SYMBOL_NS_GPL",
    "EXPORT_TRACEPOINT_SYMBOL", "EXPORT_TRACEPOINT_SYMBOL_GPL")

  /** Does this unparsed declaration start with one of them? */
  def isKernelMeta(code: String): Boolean = {
    val head = code.trim.takeWhile(c => c.isLetterOrDigit || c == '_')
    kernelMetaMacros.contains(head)
  }


  val syncPrimitives: Set[String] = Set(
    "spin_lock", "spin_unlock", "spin_lock_irq", "spin_unlock_irq",
    "spin_lock_bh", "spin_unlock_bh", "spin_lock_nested", "spin_lock_nest_lock",
    "raw_spin_lock", "raw_spin_unlock", "raw_spin_lock_irq", "raw_spin_unlock_irq",
    "read_lock", "read_unlock", "write_lock", "write_unlock",
    "read_lock_irq", "read_unlock_irq", "write_lock_irq", "write_unlock_irq",
    "mutex_lock", "mutex_unlock", "mutex_lock_nested",
    "rcu_read_lock", "rcu_read_unlock",
    "down_read", "up_read", "down_write", "up_write",
    "local_lock", "local_unlock", "local_irq_save", "local_irq_restore",
    "preempt_disable", "preempt_enable")


  /** Joern's C frontend does not run a real preprocessor (see `run.sh`'s own note on
    * `--define`): a `#define` macro is not textually substituted before parsing.
    * Instead, every USE of one is wrapped in a synthetic CALL node named after the
    * macro itself (`dispatchType == "INLINED"`), and Joern DOES fully parse the
    * substituted expansion -- WITH the call site's own real arguments already
    * plugged in for the macro's formal parameters, confirmed live for a 2-parameter
    * case (`sqliteInt.h`'s `#define AtomicStore(PTR,VAL) (*(PTR) = (VAL))`, called as
    * `AtomicStore(&db->u1.isInterrupted, 1)`, expands to the real
    * `*(&db->u1.isInterrupted) = (1)`, not a template with `PTR`/`VAL` still free) --
    * but files it as the sole child of an otherwise-unused `BLOCK` child of that
    * wrapper, not as a sibling anyone already walking the AST would find. Left alone,
    * every one of these (`SQLITE_OK` -> `0`, `sqlite3GlobalConfig` -> the real
    * `sqlite3Config` global, `HasRowid(pTab)` -> `(pTab)->tabFlags & 0x80) == 0`, ...)
    * falls through this file's generic "ordinary named call" handling and is exported
    * as a fabricated call to a function that does not exist -- not a hole, a silently
    * WRONG translation. Confirmed corpus-wide: 11,755 zero-parameter `INLINED`
    * wrappers alone have exactly one child in that `BLOCK` and none nest (a macro
    * expanding to another macro use), so unwrapping to that single child is always
    * safe and always correct -- it is exactly what a real preprocessor would have
    * handed the parser. (An EARLIER version of this comment claimed function-like
    * macros were a separate, unsafe case whose `BLOCK` stays empty -- that was a bug
    * in the diagnostic that found it, not a real Joern limitation: re-checked live,
    * `MAX(a,b)`, `HasRowid(pTab)`, `IsView(pTab)`, `OptimizationDisabled(db,mask)` all
    * carry a fully-substituted, single-child `BLOCK` exactly like the zero-parameter
    * case, and this function already handles them today with no extra code, since
    * the match below never actually looked at parameter count.)
    *
    * Also cancels `*(&e)` to plain `e`: dereferencing an address-of is definitionally
    * a no-op (whatever lvalue `e` names, `*&e` names the identical one), and `&`
    * requires an lvalue operand, so `e` can never itself carry a side effect this
    * cancellation would risk duplicating. This exact shape is what the macro
    * expansion above hands back for any WSD-style load/store macro
    * (`AtomicStore`/`AtomicLoad`, and their SQLite siblings) once the real pointer
    * argument is substituted in for the macro's own dereferenced parameter -- without
    * it, `*(&db->u1.isInterrupted) = 1` looks like a raw, untracked pointer write and
    * holes, when the macro was really just a stylised `db->u1.isInterrupted = 1`. */
  def unwrapMacro(n: AstNode): AstNode = n match {
    case c: Call if c.dispatchType == "INLINED" =>
      c.astChildren.collect { case b: Block => b }.headOption
        .map(_.astChildren.collect { case a: AstNode => a }.l)
        .filter(_.size == 1)
        .map(cs => unwrapMacro(cs.head))
        .getOrElse(n)
    case c: Call if callName(c) == "<operator>.indirection" =>
      c.astChildren.collect { case a: AstNode => a }.l match {
        case List(ao: Call) if callName(ao) == "<operator>.addressOf" =>
          ao.astChildren.collect { case a: AstNode => a }.l match {
            case List(inner) => unwrapMacro(inner)
            case _            => n
          }
        case _ => n
      }
    case _ => n
  }

  def kidsOf(n: AstNode): List[AstNode] = {
    val kids = n.astChildren.collect { case a: AstNode => a }.map(unwrapMacro).l
    // Python type recovery adds METHOD_REF annotations at order -1 beside the
    // original attribute expression. They are inferred targets, not executable
    // operands: taking one as a return value bypasses descriptor lookup and self.
    kids.filterNot {
      case m: MethodRef if m.order < 0 && m.method.filename.toLowerCase.endsWith(".py") =>
        kids.exists {
          case c: Call => callName(c) == "<operator>.fieldAccess" &&
            c.code == m.code && c.lineNumber == m.lineNumber && c.columnNumber == m.columnNumber
          case _ => false
        }
      // jssrc2cpg does the same for the `push` calls it synthesises for an array literal
      // (`[a, b]` is `_tmp_0 = __ecma.Array.factory(); _tmp_0.push(a); ...`): a METHOD_REF
      // `_tmp_0:push` at order -1 with an argument index past the real ones. Taken as an
      // argument it was pushed into the array, so `[s]` evaluated to `[<fn>, s]`.
      case m: MethodRef if m.order < 0 && jsLikeFile =>
        val dotted = m.code.lastIndexOf(':') match {
          case -1 => m.code
          case i  => m.code.substring(0, i) + "." + m.code.substring(i + 1)
        }
        kids.exists {
          case c: Call => callName(c) == "<operator>.fieldAccess" && c.code == dotted
          case _ => false
        }
      case _ => false
    }
  }

  /** A block's source text with its braces and any comments stripped, leaving only
    * what would actually execute. Distinguishes a genuinely empty `{}` body (or a
    * documented no-op like `{ /* NO-OP */ }`) from a body the C frontend failed to
    * parse into any AST children despite the source showing real statements --
    * confirmed against the SQLite CPG, where every zero-child block's stripped code
    * is either empty or at least 7 characters, with nothing in between. */
  def stripBlockCode(code: String): String = {
    val braceless = code.trim.stripPrefix("{").stripSuffix("}").trim
    braceless.replaceAll("/\\*(?s:.*?)\\*/", "").replaceAll("//[^\n]*", "").trim
  }

  /** Joern's ARGUMENT index: -1 = the callee/receiver expression, 0 = the implicit
    * `self`/`this` the Python frontend threads through, >=1 = the real arguments. */
  def aidx(n: AstNode): Int = n match {
    case e: Expression => e.argumentIndex
    case _             => -1
  }

  def isOp(n: AstNode, op: String): Boolean = n match {
    case c: Call => callName(c) == canonicalOperatorName(op)
    case _       => false
  }

  // ---- Python private name mangling -----------------------------------------
  //
  // Inside a class body, CPython rewrites any identifier with **two or more leading
  // underscores and at most one trailing underscore** to `_<Class><name>`, with leading
  // underscores stripped from the class name. So `self.__maxsize` in `class Cache` is
  // really the attribute `_Cache__maxsize`, and `class _Foo`'s `__bar` is `_Foo__bar`.
  //
  // The CPG carries the *unmangled* source text on every FIELD_IDENTIFIER, so translating
  // it literally produces a read that misses and yields `unit` — the silently-wrong
  // category, not the absent category. This is the same shape as the `floorDiv` and
  // `<operator>.and` finds.
  //
  // The rewrite is **lexical and compile-time**: it depends on where the code is written,
  // not on the receiver's runtime class. That is exactly why it matters here — `Cache`'s
  // methods reach `_Cache__data` even when `self` is an `LRUCache`.
  //
  // A class's lexical path is its TypeDecl `fullName`, so the enclosing class is found the
  // same way closures found their enclosing function: walk the `fullName` prefixes and
  // test *membership* in a map of known full names, taking the simple name from the node
  // rather than splitting the string (see `enclosingFunctionBindings` for why).
  val classByFullName: Map[String, String] =
    cpg.typeDecl.isExternal(false).l
      .filter(_.method.name.l.contains("<body>"))
      .map(t => t.fullName -> t.name).toMap

  val enclClassCache = collection.mutable.HashMap.empty[String, Option[String]]

  /** The innermost class lexically enclosing `fn`, by simple name. */
  def enclosingClassOf(fn: String): Option[String] =
    enclClassCache.getOrElseUpdate(fn, {
      def go(cur: String): Option[String] = {
        val i = cur.lastIndexOf('.')
        if (i < 0) None
        else {
          val parent = cur.substring(0, i)
          classByFullName.get(parent).orElse(go(parent))
        }
      }
      go(fn)
    })

  /** CPython's rule, exactly: 2+ leading underscores, at most one trailing. `__x__` and
    * `_x` are untouched; a class whose name is all underscores does not mangle. */
  def mangleName(name: String, cls: Option[String]): String = cls match {
    case Some(c) if name.startsWith("__") && !name.endsWith("__") =>
      val bare = c.dropWhile(_ == '_')
      if (bare.isEmpty) name else "_" + bare + name
    case _ => name
  }

  /** The class lexically enclosing the method currently being translated. Mangling is a
    * property of the *writing* site, so this is the method's own class, never the
    * receiver's. */
  var currentClass: Option[String] = None

  /** The two CPG spellings of "select a field of something".
    *
    * C and C++ distinguish `o.f` (`fieldAccess`) from `p->f` (`indirectFieldAccess`), and
    * Joern keeps the distinction. **Core does not need it.** A `Val.ref` *is* the object,
    * so `Expr.field` on a ref already looks the field up in the heap object it names;
    * `p->f` and `(*p).f` are the same expression, and both are `Expr.field`. The C++
    * frontend gives `indirectFieldAccess` exactly the shape `fieldAccess` has —
    * `[pointerExpr, FIELD_IDENTIFIER]` — so this is a *mapping* gap, not a semantics gap,
    * and closing it is one line here rather than a constructor in `Syntax.lean`.
    *
    * Same story for `p[i]`: `indirectIndexAccess` has `indexAccess`'s shape and
    * `Expr.index`'s meaning. (What `Expr.index` then *does* with a C array is a separate
    * question, and the answer is an honest `index:unsupported` hole at run time — the
    * array itself has no Core value. The mapping is still the right one: it puts the
    * ignorance on the array, where it belongs, instead of on the subscript syntax.) */
  val fieldOps = Set("<operator>.fieldAccess", "<operator>.indirectFieldAccess")
  val indexOps = Set("<operator>.indexAccess", "<operator>.indirectIndexAccess")

  /** `e.f` — a fieldAccess is [receiver, FIELD_IDENTIFIER], except that when the Python
    * frontend has *resolved* the attribute it prepends the resolved METHOD_REF/TYPE_REF,
    * giving [METHOD_REF, receiver, FIELD_IDENTIFIER]. */
  def asField(n: AstNode): Option[(AstNode, String)] = n match {
    case c: Call if fieldOps.contains(callName(c)) =>
      val k = kidsOf(c)
      k.lastOption match {
        // The attribute name is mangled here, once, so every consumer — `field`,
        // `setField`, and the `mcall` method name, which all read it from this one
        // place — stays consistent with the definition names mangled below.
        case Some(f: FieldIdentifier) if k.size >= 2 =>
          Some((k(k.size - 2), mangleName(f.canonicalName, currentClass)))
        case _                                       => None
      }
    case _ => None
  }

  /** A resolved attribute reference: `Cls.meth` where Joern already knows the target. */
  def resolvedRef(n: AstNode): Option[AstNode] = n match {
    case c: Call if fieldOps.contains(callName(c)) =>
      kidsOf(c) match {
        // Python's inferred METHOD_REF is not proof of a static class access.
        // An instance attribute can be a descriptor or shadow the inferred method.
        case (m: MethodRef) :: (_: TypeRef) :: _ :: Nil => Some(m)
        case (m: MethodRef) :: _ :: _ :: Nil if !c.method.filename.toLowerCase.endsWith(".py") => Some(m)
        case (t: TypeRef) :: _ :: _ :: Nil   => Some(t)
        case _                               => None
      }
    case _ => None
  }

  /** `e[i]`. */
  def asIndex(n: AstNode): Option[(AstNode, AstNode)] = n match {
    case c: Call if indexOps.contains(callName(c)) =>
      kidsOf(c) match {
        case a :: b :: Nil => Some((a, b))
        case _             => None
      }
    case _ => None
  }

  /** `xs[lo:hi:st]`. Joern's Python frontend emits ONE call, `<operator>.slice`, with the
    * receiver as its first child and the bounds after it -- which is how `del xs[a:b]`
    * came to be labelled `op:delete-slice` (the `<operator>.delete` child's own name) rather
    * than falling into the `indexAccess` case. `pysrc2cpg`'s `createSliceCall` takes three
    * `Option`s, one per bound.
    *
    * What could not be checked without running the frontend: how an OMITTED bound is
    * spelled -- a `None` literal in place, or a shorter child list. `sliceBoundJson` accepts
    * a `None` literal/identifier as "omitted"; the lowering sites require exactly three
    * bounds and hole otherwise (`op:slice-shape`), because guessing which of two bounds is
    * the upper one is the silent-wrong failure this exporter exists to avoid. If the
    * frontend omits children instead, every slice holes until this is corrected -- the
    * safe direction, and visible on the first export. */
  def asSlice(n: AstNode): Option[(AstNode, List[AstNode])] = n match {
    case c: Call if callName(c) == "<operator>.slice" =>
      kidsOf(c) match {
        case recv :: bounds if bounds.size <= 3 => Some((recv, bounds))
        case _ => None
      }
    case _ => None
  }

  /** Python's `None` as a slice bound. Deliberately NOT `isNullLiteral`, which also
    * accepts a literal zero -- and `xs[0:2]` has a real bound of `0`. */
  def isNoneBound(b: AstNode): Boolean = b match {
    case l: Literal    => l.code.trim == "None"
    case i: Identifier => i.name == "None"
    case _             => false
  }

  val pureArithOps = Set("<operator>.addition", "<operator>.subtraction", "<operator>.multiplication",
    "<operator>.and", "<operator>.or", "<operator>.xor", "<operator>.shiftLeft",
    "<operator>.arithmeticShiftRight", "<operator>.logicalShiftRight")
  val pureDivOps = Set("<operator>.division", "<operator>.modulo")
  def plainCFile: Boolean = Option(currentFile).exists(_.matches(".*\\.[ch]$"))
  /** A file the C/C++ frontend (c2cpg) produced, whose `for` children carry clause ORDER. */
  def c2cpgFile: Boolean = Option(currentFile).exists(_.matches(".*\\.(c|h|cc|cpp|cxx|hh|hpp|hxx)$"))

  /** Re-evaluable without observable effect. Augmented assignment (`o.f += 1`) is
    * desugared by duplicating the target expression, which is only faithful if
    * evaluating it twice is the same as evaluating it once. */
  def pureNode(n: AstNode): Boolean = n match {
    case _: Identifier | _: Literal | _: MethodParameterIn | _: TypeRef | _: MethodRef => true
    case c: Call if fieldOps.contains(callName(c)) =>
      asField(c).exists(p => pureNode(p._1))
    case c: Call if indexOps.contains(callName(c)) =>
      asIndex(c).exists(p => pureNode(p._1) && pureNode(p._2))
    case _ => false
  }

  /** Spec 011 T065: `pureNode`, plus C arithmetic on re-evaluable operands. Used ONLY
    * where an augmented-assignment target is duplicated (`a[i/32] |= m` becomes
    * `a[i/32] = a[i/32] | m`): arithmetic has no effect and the same inputs give the
    * same result or the same hole, so the second evaluation reads the same element.
    * `/` and `%` only by a non-zero integer literal, so the copy adds no possible trap.
    * Deliberately not part of `pureNode`, whose callers may also DROP an evaluation
    * (`(void)(x + y)`, block temporaries) and would then hide signed-overflow UB.
    * Plain C only: C++ operators may be user functions, JavaScript `+` may run `valueOf`. */
  def reevaluable(n: AstNode): Boolean = pureNode(n) || (n match {
    case c: Call if fieldOps.contains(callName(c)) =>
      asField(c).exists(p => reevaluable(p._1))
    case c: Call if indexOps.contains(callName(c)) =>
      asIndex(c).exists(p => reevaluable(p._1) && reevaluable(p._2))
    case c: Call if plainCFile && kidsOf(c).size == 2 && kidsOf(c).forall(reevaluable) =>
      pureArithOps.contains(callName(c)) ||
        (pureDivOps.contains(callName(c)) && nonZeroIntLiteral(kidsOf(c)(1)))
    case c: Call if plainCFile && kidsOf(c).size == 1 && kidsOf(c).forall(reevaluable) =>
      Set("<operator>.minus", "<operator>.plus", "<operator>.not").contains(callName(c))
    case _ => false
  })
  def nonZeroIntLiteral(n: AstNode): Boolean = n match {
    case l: Literal => cIntegerLiteralType(l.code).isDefined &&
      scala.util.Try(BigInt(l.code.trim.toLowerCase.replaceAll("[ul]+$", "").stripPrefix("0x"),
        if (l.code.trim.toLowerCase.startsWith("0x")) 16 else 10) != 0).getOrElse(false)
    case _ => false
  }

  /** `pureNode`, plus the container displays. Core's lists/tuples/dicts are *values*
    * (`Val.list`/`Val.tuple`/`Val.dict`), not heap objects, so building one allocates
    * nothing observable and re-evaluating `{}` is indistinguishable from evaluating it
    * once. This is what makes the frontend's `tmp0 = {}; tmp0` blocks removable. */
  def pureExpr(n: AstNode): Boolean = pureNode(n) || (n match {
    case c: Call if callName(c) == "<operator>.listLiteral" ||
                    callName(c) == "<operator>.tupleLiteral" ||
                    callName(c) == "<operator>.dictLiteral" => kidsOf(c).forall(pureExpr)
    case _ => false
  })

  // Classes declared in the analysed code. A call to one of these is construction, not
  // a plain function call. Joern usually marks it by resolving to `...Cls.__init__`, but
  // not always (unresolved bases, decorated classes), so we keep the name set as a
  // second, still-conservative signal.
  // A TYPE_DECL is also emitted for every *function* (its function-object type), so the
  // name alone would classify `f(x)` as construction. A TYPE_DECL from a real `class`
  // statement is the one carrying a `<body>` method for the class body.
  val classNames: Set[String] =
    cpg.typeDecl.isExternal(false).l
      .filter(_.method.name.l.contains("<body>"))
      .map(_.name).filterNot(_.contains("<")).toSet

  // ---- classes with a builtin base type --------------------------------------
  //
  // `class _HashedTuple(tuple)` is not an ordinary class: in CPython the instance *is* a
  // tuple, and `hashkey(0) == (0,)` is `True`. Core models this with `Val.bobj`, keyed by
  // `Program.builtinBases`, and the base is visible right here in the CPG and was
  // previously discarded. See STRATEGY.md §31/§33/§34 and `Autoform/BuiltinBase.lean`.
  //
  // Deliberately conservative in three ways, because a *wrong* base is a silent wrong
  // answer while a missing one is just the old opaque-reference behaviour:
  //
  //   * exactly one base, so multiple inheritance is never guessed at;
  //   * that base must be one of the four builtins `Core.BuiltinBase` models — `object`,
  //     `Exception` and everything transitive are left alone;
  //   * a short class name that resolves to two *different* bases anywhere in the corpus
  //     is dropped entirely, because `Expr.alloc` carries only the short name.
  val modelledBases = Set("tuple", "list", "dict", "str")

  val builtinBaseRows: List[(String, String, String)] =
    cpg.typeDecl.isExternal(false).l
      .filter(_.method.name.l.contains("<body>"))
      .filterNot(_.name.contains("<"))
      .flatMap { td =>
        val bases = td.inheritsFromTypeFullName
          .filterNot(b => b.isEmpty || b == "ANY" || b == "object" || b.endsWith(".object"))
        if (bases.size != 1) None
        else {
          // `tuple`, `builtins.tuple`, `__builtin.tuple`, `<unresolvedNamespace>.tuple`:
          // the frontends disagree on the prefix, never on the last segment.
          val short = bases.head.split('.').last.split(':').last
          if (modelledBases.contains(short)) Some((td.filename, td.name, short)) else None
        }
      }

  val conflictingBaseNames: Set[String] =
    builtinBaseRows.groupBy(_._2)
      .collect { case (n, rs) if rs.map(_._3).distinct.size > 1 => n }.toSet

  /** Builtin bases of the classes declared in one file, by short class name. */
  val classBasesByFile: Map[String, Map[String, String]] =
    builtinBaseRows.filterNot(r => conflictingBaseNames.contains(r._2))
      .groupBy(_._1).map { case (f, rs) => f -> rs.map(r => r._2 -> r._3).toMap }

  // ---- the corpus's own exception classes ------------------------------------------
  //
  // Python reference §8.4.1: a raised exception matches an `except` clause naming "the
  // class or a non-virtual base class of the exception object, or a tuple that contains
  // such a class". Core dispatches on the class NAME, so for a class the corpus defines
  // (`class RequestException(IOError)`) the handler's accepted set has to be closed over
  // the corpus hierarchy here, and `Program.excClasses` has to name every such class so
  // `Stmt.raise` accepts it (`Semantics.lean`, `pythonRaise`). Single-inheritance only,
  // and a short name bound to two different bases anywhere is dropped -- a wrong base is
  // a silent wrong answer, a missing one is the old hole.
  val pyClassBases: Map[String, String] = {
    val rows = cpg.typeDecl.isExternal(false).l
      .filter(td => td.filename.endsWith(".py"))
      .filter(_.method.name.l.contains("<body>"))
      .filterNot(_.name.contains("<"))
      .flatMap { td =>
        val bases = td.inheritsFromTypeFullName
          .filterNot(b => b.isEmpty || b == "ANY" || b == "object" || b.endsWith(".object"))
        if (bases.size != 1) None
        else Some(td.name -> bases.head.split('.').last.split(':').last)
      }
    val conflicting = rows.groupBy(_._1)
      .collect { case (n, rs) if rs.map(_._2).distinct.size > 1 => n }.toSet
    rows.filterNot(r => conflicting.contains(r._1)).toMap
  }
  /** The builtin hierarchy as the decoder reports it for a file (`exceptionBases`). */
  def excBasesOf(info: ujson.Value): Map[String, List[String]] =
    info.obj.get("exceptionBases").map(_.obj.map { case (k, v) => k -> v.arr.map(_.str).toList }.toMap)
      .getOrElse(Map.empty)
  def representedOf(info: ujson.Value): List[String] =
    info.obj.get("represented").map(_.arr.map(_.str).toList).getOrElse(Nil)
  /** Ancestors of a class: corpus bases first, then the builtin chain. Bounded by the
    * class count so a cyclic (mis-)declaration terminates. */
  def excAncestors(name: String, bb: Map[String, List[String]]): List[String] = {
    var cur = name; var acc = List.empty[String]; var steps = 0
    while (steps <= pyClassBases.size && pyClassBases.contains(cur)) {
      val b = pyClassBases(cur); acc = acc :+ b; cur = b; steps += 1
    }
    acc ++ bb.getOrElse(cur, Nil)
  }
  def isCorpusException(name: String, bb: Map[String, List[String]]): Boolean =
    pyClassBases.contains(name) && excAncestors(name, bb).contains("BaseException")
  def corpusExceptionClasses(bb: Map[String, List[String]]): List[String] =
    pyClassBases.keys.filter(isCorpusException(_, bb)).toList.sorted
  var exceptionBindings: Set[String] = Set.empty
  /** The pending-exception temporaries of the `except` handlers currently being
    * translated, innermost first: what a bare `raise` re-raises (reference §7.8, "The
    * raise statement": "If no expressions are present, `raise` re-raises the exception
    * that is currently being handled"). */
  var pendingExceptions: List[String] = Nil

  // ---- lexical scope analysis ------------------------------------------------
  //
  // Joern's `fullName` *is* the lexical nesting path: `f.py:<module>.outer.inner`,
  // `f.py:<module>.Cls.<body>.meth`. So the scope chain is recoverable by prefix, with no
  // need to walk AST parent edges (which differ between frontends).
  //
  // We need it for exactly one decision: is a `METHOD_REF` a plain `fnref` (a top-level
  // function, resolvable by name) or a `closure` (it reads a variable of an enclosing
  // *function*)? Module-level names are not captures — `Expr.name` falls back to the
  // globals frame — and class bodies are not a closure scope in Python, so only enclosing
  // function scopes count.
  val allMethods   = cpg.method.isExternal(false).l
  val methodByName = allMethods.map(m => m.fullName -> m).toMap

  /** `009-reduce-remaining-holes-4`: every REAL, in-program function's own bare
    * (unqualified) name -- the collision guard for translating a `pointerCall`
    * whose callee is a bare VARIABLE (`op(...)`) as `Expr.call(varName, args)`
    * directly, trusting `Semantics.lean`'s own EXISTING dynamic-dispatch
    * fallback (`ctx.resolve f` fails for a variable name, then `ρ.get f` finds
    * the `Val.fn` the variable actually holds -- confirmed live, via two
    * standalone Lean fixtures run through the real interpreter this session,
    * including one where the SAME variable holds two DIFFERENT functions
    * depending on a runtime condition, matching SQLite's own real
    * `xConstruct = isLegacy ? xCreate : xConnect` idiom exactly). That fallback
    * is safe ONLY if `ctx.resolve(varName)` is GUARANTEED to fail -- and
    * `Ctx.resolve` tries an EXACT name match first, then a unique SUFFIX match
    * (`fullName.endsWith("." + varName)`) -- so a local variable whose OWN name
    * happens to equal some REAL, unrelated function's bare name anywhere in the
    * program would be silently resolved to THAT function instead of dispatching
    * through the variable's own value. This set names every bare function name
    * this program has, so the new `pointerCall` case can refuse to fire when
    * the variable's name collides with one, falling through to the honest hole
    * instead of risking exactly the silent-wrong-answer failure mode this
    * project's whole history has fought against. */
  lazy val anyFunctionBareName: Set[String] = allMethods.map(_.name).toSet

  /** Names a method binds itself: parameters plus identifier assignment targets — which
    * is exactly Python's rule (a name assigned anywhere in a body is local throughout),
    * minus the names a `global`/`nonlocal` statement explicitly un-localises.
    *
    * `m.local` is deliberately **not** used. A CPG fact that defeats the obvious version
    * of this analysis: pysrc2cpg emits a LOCAL in the *inner* method for every name it
    * closes over, and for module-level names it reads — `inner` has `locals = [k]` even
    * though `k` is the enclosing function's parameter. LOCAL here is a *reference*
    * declaration, not a binding, so trusting it reports that nothing ever captures. */
  val boundOf: Map[String, Set[String]] = allMethods.map { m =>
    val assigned = m.body.ast.isCall
      .filter(c => callName(c).startsWith("<operator>.assignment"))
      .l.flatMap(c => kidsOf(c).headOption).collect { case i: Identifier => i.name }.toSet
    val unlocalised = m.body.ast.collect {
      case u: Unknown if u.code.trim.startsWith("global ") || u.code.trim.startsWith("nonlocal ") =>
        u.code.trim.dropWhile(_ != ' ').split(",").map(_.trim).filter(_.nonEmpty)
    }.l.flatten.toSet
    m.fullName -> ((m.parameter.name.toSet ++ assigned) -- unlocalised)
  }.toMap

  /** Identifier names a method mentions in its own body (not its nested methods'). */
  val usedOf: Map[String, Set[String]] = allMethods.map { m =>
    m.fullName -> m.body.ast.isIdentifier.filter(_.method.fullName == m.fullName).name.toSet
  }.toMap

  /** Methods lexically nested one level inside `fn`. */
  val nestedOf: Map[String, List[String]] =
    allMethods.map(_.fullName).groupBy { fn =>
      val i = fn.lastIndexOf('.')
      if (i < 0) "" else fn.substring(0, i)
    }.withDefaultValue(Nil)

  /** Free names of a method, including those its nested definitions leave free:
    *   free(m) = (used(m) ∪ ⋃ free(nested)) \ bound(m)
    * The nesting relation is a prefix order, so this terminates. */
  def freeOf(fn: String): Set[String] = {
    val used   = usedOf.getOrElse(fn, Set.empty)
    val inner  = nestedOf(fn).filter(_ != fn).flatMap(freeOf).toSet
    (used ++ inner) -- boundOf.getOrElse(fn, Set.empty)
  }

  /** Names bound by the enclosing *function* scopes of `fn` — skipping `<module>`
    * (globals) and `<body>`/`<meta>` (class bodies, which Python does not close over). */
  def enclosingFunctionBindings(fn: String): Set[String] = {
    def go(cur: String, acc: Set[String]): Set[String] = {
      val i = cur.lastIndexOf('.')
      if (i < 0) acc
      else {
        val parent = cur.substring(0, i)
        // The *simple* name has to come from the node, not from splitting the fullName:
        // `cachetools/keys.py:<module>` ends in a dot-segment `py:<module>`, so string
        // surgery would classify the module scope as an ordinary function and report that
        // every module-level `def` captures the module.
        val isFunctionScope =
          methodByName.get(parent).exists(p => !p.name.startsWith("<"))
        go(parent, if (isFunctionScope) acc ++ boundOf.getOrElse(parent, Set.empty) else acc)
      }
    }
    go(fn, Set.empty)
  }

  /** Every file-level pseudo-method, keyed by its `fullName` (`pkg/mod.py:<module>`).
    * This is the import resolver's whole notion of "a module in the analysed program". */
  val moduleFullNames: Set[String] =
    allMethods.filter(m => m.name == "<module>" || m.name == "<global>").map(_.fullName).toSet

  /** The file-level pseudo-method for a slash-separated module path, if the analysed
    * program contains it — either `p.py` or the package `p/__init__.py`. */
  def moduleAt(path: String): Option[String] = {
    // The empty path is the parse root itself. `moduleAtTolerant` never asks for it (see
    // the note there: the root would answer `import os` as readily as `import ansible`),
    // so no caller reaches this today. It is written out rather than left to
    // `"" + ".py:<module>"` accidentally matching a file literally named `.py`, because
    // `modulePath` does fold the root package to `""` and a future caller will pass it.
    if (path.isEmpty) {
      if (moduleFullNames.contains("__init__.py:<module>")) Some("__init__.py:<module>")
      else None
    } else {
      val a = path + ".py:<module>"
      val b = path + "/__init__.py:<module>"
      if (moduleFullNames.contains(a)) Some(a)
      else if (moduleFullNames.contains(b)) Some(b)
      else None
    }
  }

  /** `moduleAt`, tolerating the package prefix the parse root already stands for.
    *
    * An absolute import names a module by its *installed* path: `from ansible.errors
    * import AnsibleError`. But a CPG is built from a directory, and that directory is
    * usually the package itself — parse `ansible/lib/ansible` and `ansible.errors` lives
    * at `errors.py`, not `ansible/errors.py`. `moduleAt` therefore missed every
    * first-party absolute import and reported it `import:unresolved`, which on Ansible was
    * 3,550 holes — the single largest category in the corpus, and not a language gap at
    * all.
    *
    * So: try the path as given, then try dropping leading segments one at a time. Only a
    * module that actually exists in this CPG can match, and a shorter path is tried only
    * after every longer one has failed, so this cannot prefer a wrong module over a right
    * one. It CAN match a same-named module from a different package if the real target is
    * absent from the CPG — a genuine risk, and the reason the resolved name is recorded
    * rather than assumed. */
  def moduleAtTolerant(path: String): Option[String] = {
    val segs = path.split('/').filter(_.nonEmpty).toList
    // `until`, not `to`, and deliberately. Dropping *every* segment would ask for the
    // parse root, which is what a bare `import ansible` names when the CPG was built from
    // the `ansible` package itself -- but the CPG does not record the name of the
    // directory it was built from, so `import ansible` and `import os` are the same shape
    // and the root would answer both. Resolving `os` to the analysed package is a silent
    // mistranslation of every stdlib import; leaving the root package unnameable is a
    // hole. The hole wins.
    (0 until segs.length).view
      .map(i => moduleAt(segs.drop(i).mkString("/")))
      .collectFirst { case Some(m) => m }
  }

  /** A function value that reads a variable of an enclosing function is a *closure*;
    * one that does not is an `fnref`, which is cheaper and needs no captured frame. */
  val capturesEnv: Map[String, Boolean] = allMethods.map { m =>
    m.fullName -> freeOf(m.fullName).intersect(enclosingFunctionBindings(m.fullName)).nonEmpty
  }.toMap

  /** A method *definition* mangles too: `def __touch` in `class LRUCache` is stored as
    * `_LRUCache__touch`. Reference and definition must be mangled together — mangling
    * only the reference would trade a silently-wrong field read for a silently
    * unresolvable call, which is not an improvement. */
  def mangledFullName(fn: String): String = methodByName.get(fn) match {
    case Some(m) if fn.endsWith(m.name) =>
      val mg = mangleName(m.name, enclosingClassOf(fn))
      if (mg == m.name) fn else fn.dropRight(m.name.length) + mg
    case _ => fn
  }

  /** `target` is the *unmangled* CPG fullName: capture analysis is keyed on it, and the
    * emitted name is mangled on the way out so it matches the exported definition. */
  def fnValue(target: String): ujson.Obj = {
    // The function object a definition creates is its RAW body; an applied decorator
    // receives it, and the source name is rebound to the decorators' result.
    val out = if (decoratedApplied.contains(target)) rawBodyName(target) else mangledFullName(target)
    if (capturesEnv.getOrElse(target, false)) ujson.Obj("k" -> "closure", "f" -> out)
    else ujson.Obj("k" -> "fnref", "v" -> out)
  }

  /** A class used as a value. Usually an `fnref` — but a class *defined inside a function*
    * whose methods read that function's variables carries an environment, and `Expr.closure`
    * names a function, not a class. `Expr.classClosure` is the constructor for that case:
    * it captures the environment at the point the `class` statement runs, `Expr.alloc`
    * stores it on the instance, and method dispatch on such an instance resolves free
    * names against it. Handing back a plain `fnref` here — the thing this refused to do
    * while there was no constructor — would have produced methods whose names were unbound. */
  def typeValue(target: String): ujson.Obj = {
    val cls = target.stripSuffix("<meta>")
    val captures = allMethods.exists(m =>
      m.fullName.startsWith(cls + ".") && capturesEnv.getOrElse(m.fullName, false))
    if (captures) ujson.Obj("k" -> "classClosure", "c" -> target)
    else ujson.Obj("k" -> "fnref", "v" -> target)
  }

  // ---- module objects ---------------------------------------------------------
  //
  // ## What a module is, in Core
  //
  // `import functools` used to be a hole because Core has no module value, and pointing
  // the name at `fnref "functools"` would claim `functools.reduce` is an attribute of a
  // *function*. But a module does not need a new `Val` constructor: it is an **object**.
  // `Obj` has a class and a field table, `Expr.field` on a `Val.ref` already reads a
  // field from the heap, and `Stmt.setField` already writes one — so a module is an
  // object whose fields are its top-level names, and `os.path.join` is an ordinary field
  // access with no new semantics at all.
  //
  // ## Where they come from
  //
  // One synthetic zero-argument initializer, `<module-objects>:<module>`, emitted **first**
  // in `moduleInits`. Its body allocates one object per Python module of this CPG and
  // binds it into the globals frame under a reserved key, then writes the members. All
  // allocations precede all field writes, so a package that contains a module which
  // imports the package back (`ansible` / `ansible.errors`) is fine, and nesting is
  // unbounded: `a.b.c.d` is three field reads.
  //
  // ## What a module object contains
  //
  // The initializer writes the members whose value the CPG fixes: the module's top-level
  // **functions**, **classes**, **aliases** of either and **submodules**. Module-level
  // *data* (`__version__ = "7.1.7"`, `_available_shells = {...}`) is a member too, but it
  // is NOT written here: its value depends on the module body having run, and copying it
  // at init time would capture it before the body computed it. It is written by the
  // module's OWN body instead -- `bindName` lowers every module-level binding to the
  // globals-frame write plus a `setField` on this module object -- which is the Language
  // Reference's own model: §3.2.9 (Modules), "a module object has a namespace implemented
  // by a dictionary ... attribute references are translated to lookups in this dictionary,
  // e.g. `m.x` is equivalent to `m.__dict__["x"]`", and §5.4.1 (Loaders), the body
  // executes "in the module's global name space (`module.__dict__`)". `from m import x`
  // is then a read of that field at import time (§7.11: "a reference to that value is
  // stored in the current namespace"), and `m.x` a read at use time.
  //
  // A miss is still loud. `Semantics.evalExpr`'s `.field` case answers `unit` for a field
  // an ordinary object does not have — a documented hazard — and for a module object it
  // instead answers the hole `module-attr:<name>` (CPython: `AttributeError`). That is why
  // the class name carries the `<module>` prefix: it is the marker the interpreter tests,
  // and no `class` statement in any language can produce a class of that name.
  //
  // ## Cost
  //
  // One heap object per module (Ansible: 584) allocated once by `initGlobals`, plus one
  // `setField` per exported member. Linear in the program, paid once, and nothing in the
  // per-call path changes.

  /** Python modules of this CPG. `<global>` — the C frontend's file scope — is excluded:
    * this is Python's `import`, and a C translation unit is not a value. */
  val pyModuleFullNames: List[String] =
    moduleFullNames.filter(_.endsWith(".py:<module>")).toList.sorted

  /** The globals key, and the class name, of a module object. The `<module>` prefix is
    * the marker `Semantics` tests to turn a missing attribute into a hole. */
  def moduleKey(mod: String): String = "<module>" + mod.stripSuffix(":<module>")

  /** A module's dotted path in slash form, with `/__init__` folded away, so that a
    * package and the modules inside it stand in a parent/child relation:
    * `cachetools/__init__.py:<module>` is `cachetools`, and the parse root is `""`. */
  def modulePath(mod: String): String = {
    val f = mod.stripSuffix(".py:<module>")
    if (f == "__init__") "" else if (f.endsWith("/__init__")) f.dropRight("/__init__".length) else f
  }

  /** A module used as a value: a read of the reserved global the initializer bound. */
  def moduleRef(mod: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> moduleKey(mod))

  /** Module-level **aliases**: `to_native = to_text` at file scope, where the right-hand
    * side names a top-level function or class of the same module.
    *
    * This is the one kind of module-level assignment whose value is fixed by the CPG
    * rather than by when the module body ran, so it is the one kind that can be a member
    * without the ordering problem that keeps module-level data out. It is not a
    * curiosity: `to_native = to_text` in `module_utils/common/text/converters.py` is
    * imported 87 times in Ansible, and every one of them was a hole.
    *
    * An alias to anything else — another module-level variable, a call, a conditional
    * rebinding — is *not* collected: its value depends on execution and a fixed field
    * would be a guess. Nor is a name assigned more than once, since which assignment a
    * later import sees is a flow-sensitive question and this is not a flow analysis. */
  val moduleAliasesOf: String => List[(String, String)] = {
    val cache = collection.mutable.HashMap.empty[String, List[(String, String)]]
    mod => cache.getOrElseUpdate(mod, methodByName.get(mod) match {
      case None => Nil
      case Some(m) =>
        val pairs = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
          .flatMap(a => kidsOf(a) match {
            case (t: Identifier) :: (r: Identifier) :: Nil => Some(t.name -> r.name)
            case _                                         => None
          })
        pairs.groupBy(_._1).collect { case (k, List(one)) => k -> one._2 }.toList
          .filter { case (k, v) =>
            k != v &&
            (methodByName.contains(mod + "." + v) || classByFullName.contains(mod + "." + v)) &&
            !decoratedApplied.contains(mod + "." + v) &&
            !methodByName.contains(mod + "." + k) && !classByFullName.contains(mod + "." + k)
          }.sortBy(_._1)
    })
  }

  /** The value a module-level alias stands for. */
  def aliasValue(mod: String, target: String): ujson.Obj =
    if (methodByName.contains(mod + "." + target)) fnValue(mod + "." + target)
    else typeValue(mod + "." + target + "<meta>")

  /** Resolve lexical class identities without borrowing a similarly named class
    * from another module. Imported/dynamic bases remain visible unresolved names
    * until their binding has been recovered. */
  def classIdentity(mod: String, scope: String, spelling: String,
                    allocation: Boolean = false): Option[String] = {
    val parents = scope.split('.').toList.filter(_.nonEmpty).dropRight(1)
    (parents.length to 0 by -1).iterator.filter { size =>
      // A method's unqualified names do not close over the enclosing class
      // namespace. Enclosing function scopes can still supply a local class.
      !allocation || size == 0 ||
        !classByFullName.contains(mod + "." + parents.take(size).mkString("."))
    }.map { size =>
      mod + "." + (parents.take(size) :+ spelling).mkString(".")
    }.find(classByFullName.contains)
  }

  /** The exported members of a module the CPG fixes: top-level functions, top-level
    * classes, aliases of either, and immediate submodules. Module-level *data* is written
    * by the module body itself (`bindName`); see the note above. */
  def moduleMembers(mod: String): List[(String, ujson.Value)] = {
    def simple(k: String): Option[String] = {
      val n = k.drop(mod.length + 1)
      if (k.startsWith(mod + ".") && !n.contains('.') && !n.contains('<') && n.nonEmpty)
        Some(n) else None
    }
    // A decorated definition's value is the decorators' result, fixed only when the
    // module body runs (Language Reference §8.7), so it is not a member here; the body
    // binds it, and a read before that is the module's `module-attr:` gap.
    val fns = methodByName.keys.toList.filterNot(decoratedApplied.contains)
      .flatMap(k => simple(k).map(n => n -> (fnValue(k): ujson.Value)))
    val cls = classByFullName.keys.toList.flatMap(k =>
      simple(k).map(n => n -> (typeValue(k + "<meta>"): ujson.Value)))
    val als = moduleAliasesOf(mod).map { case (n, t) => n -> (aliasValue(mod, t): ujson.Value) }
    val here   = modulePath(mod)
    val prefix = if (here.isEmpty) "" else here + "/"
    val subs = pyModuleFullNames.filter { m2 =>
      val p = modulePath(m2)
      m2 != mod && p.startsWith(prefix) && p.length > prefix.length &&
        !p.drop(prefix.length).contains('/')
    }.map(m2 => modulePath(m2).drop(prefix.length) -> (moduleRef(m2): ujson.Value))
    // A name defined twice (a `def` shadowed by a submodule of the same name) keeps the
    // first in this fixed order rather than being decided by map iteration order, so the
    // export stays deterministic.
    (fns.sortBy(_._1) ++ cls.sortBy(_._1) ++ als.sortBy(_._1) ++ subs.sortBy(_._1))
      .foldLeft((Set.empty[String], List.empty[(String, ujson.Value)])) {
        case ((seen, acc), (n, v)) => if (seen(n)) (seen, acc) else (seen + n, (n, v) :: acc)
      }._2.reverse
  }

  /** The synthetic initializer that builds every module object, or `None` when this CPG
    * has no Python modules — which is what keeps C/C++/Java/Go/JS corpora byte-identical. */
  def moduleObjectsInit: Option[ujson.Obj] =
    if (pyModuleFullNames.isEmpty) None
    else {
      val allocs: List[ujson.Value] = pyModuleFullNames.map(m =>
        ujson.Obj("k" -> "setGlobal", "x" -> moduleKey(m),
                  "e" -> ujson.Obj("k" -> "alloc", "cls" -> moduleKey(m),
                                   "args" -> ujson.Arr())))
      val sets: List[ujson.Value] = pyModuleFullNames.flatMap(m =>
        moduleMembers(m).map { case (f, v) =>
          ujson.Obj("k" -> "setField", "r" -> moduleRef(m), "f" -> f, "v" -> v)
        })
      // Class-level sentinels -- `__marker = object()` in a class body. A class body is
      // not run as a function in Core, so the binding is written here, under the key
      // `Semantics.classAttrKey` reads, as a FRESH heap cell: `boxNew` allocates
      // unconditionally with no constructor dispatch, which is exactly what a sentinel is
      // (an identity no caller can produce). `Expr.alloc "object"` would be wrong here:
      // `resolveMethod` falls back to a suffix match on `__init__` and could run some
      // class's constructor on it. Only the `= object()` shape is written; any other
      // class-level initialiser stays unrepresented and a default naming it holes at the
      // call (`default:<p>:class-attr-unresolved`) rather than being guessed at.
      val sentinels: List[ujson.Value] = pyModuleFullNames.flatMap { m =>
        pythonHandlers(m.stripSuffix(":<module>")).toList.flatMap { info =>
          info.obj.get("classAttrSentinels").toList.flatMap(_.arr.toList).flatMap { e =>
            val qualified = "<classattr>" + m + "." + e("owner").str + "." + e("attr").str
            List(
              ujson.Obj("k" -> "setGlobal", "x" -> qualified,
                "e" -> ujson.Obj("k" -> "boxNew", "e" -> ujson.Obj("k" -> "unit"))),
              ujson.Obj("k" -> "setGlobal",
                "x" -> ("<classattr>" + e("cls").str + "." + e("attr").str),
                "e" -> ujson.Obj("k" -> "name", "v" -> qualified)))
          }
        }
      }
      // Same iterative right-to-left construction as `seqOf`, and the same reason: an
      // O(1)-JVM-stack loop in place of `foldRight`, for this feature's second unbounded
      // producer of the same "seq" shape (research.md item 2).
      val body: ujson.Value = {
        val xs = (allocs ++ sets ++ sentinels).toArray
        if (xs.length > maxSeqChainLen) maxSeqChainLen = xs.length
        var acc: ujson.Value = ujson.Obj("k" -> "skip")
        var i = xs.length - 1
        while (i >= 0) {
          acc = ujson.Obj("k" -> "seq", "a" -> xs(i), "b" -> acc)
          i -= 1
        }
        acc
      }
      // The `:<module>` suffix is what `render_lean.py` recognises as an initializer;
      // emitting this entry before the real ones puts it first in `moduleInits`, so every
      // module object exists before any module body runs.
      Some(ujson.Obj("name" -> "<module-objects>:<module>", "file" -> "",
                     "params" -> ujson.Arr(), "body" -> body))
    }

  // ---- per-method translation state ------------------------------------------
  // `moduleScope` is set while translating a `<module>`/`<global>` pseudo-method: every
  // identifier assignment there defines a module-level binding, so it becomes `setGlobal`.
  // `declaredGlobals` holds the names a `global x` statement rebound in the current
  // function, whose assignments must also write the globals frame rather than a local.
  var moduleScope     = false
  var declaredGlobals = Set.empty[String]
  // Set while translating a method from a C-family file, where a `char*` is an address,
  // not a string value.
  var cLikeFile       = false

  /** The label a `goto` may currently be translated as a `break` for — see `methodBody`.
    * `None` everywhere except inside the prefix of a function whose single `goto` target
    * has been proved to be a structured forward jump. */
  var gotoAsBreak: Option[String] = None

  /** `009-reduce-remaining-holes-4`: `methodBody`'s own multi-label generalization of
    * `gotoAsBreak` above -- label name -> the RAW statement nodes from just after that
    * label's own position to the end of the function body. A `goto` targeting a name
    * present here translates as a fresh copy of that tail, re-translated in place
    * (`seqOf(stmts(...))`), rather than as a `break` -- see `methodBody`'s own doc
    * comment for why a single shared loop-wrapper cannot express more than one label
    * (C's own `break` is exactly as single-level as `Stmt.brk`, so nesting wrappers
    * cannot make a `break` cross more than its own innermost one) and why duplicating
    * the tail is the sound, general alternative: this is a batch, one-time AST
    * transform, so the only cost of duplication is generated-Lean size, never
    * correctness -- each copy is independently, faithfully re-translated from the
    * SAME source nodes `goto`'s own single-label sibling mechanism already reads.
    * `Map.empty` everywhere except inside a function whose gotos have been proved
    * (by `methodBody`) to be exactly this shape. */
  var gotoTailStmts: Map[String, List[AstNode]] = Map.empty
  /** `010-reach-90pct-hole-free` US6: labels whose `gotoTailStmts` expansion is
    * CURRENTLY on the Scala call stack -- a cycle guard for the `"GOTO"` dispatch
    * just below, not for `resolvedTailStmts` itself (that function's own
    * depth bound already prevents an unbounded CHAIN of DISTINCT labels).
    *
    * The gap this closes is different and real: `resolvedTailStmts` treats a
    * conditional `goto` (one wrapped in an `if`, not a bare top-level statement)
    * as "does not affect reachability" and correctly scans past it to find the
    * real exit further down -- but that conditional `goto` is still PART OF the
    * resolved tail it returns (an `if` node is opaque to the scan, its own
    * contents untouched). If that `if`'s own body is `goto L` for the SAME
    * label `L` this tail belongs to -- a genuine, common C idiom, "retry from
    * this label" (confirmed live: SQLite's own `statNext`/`statNextRestart`) --
    * then translating the resolved tail via `stmts()` reaches that inner `goto
    * L` and re-enters this SAME `"GOTO"` dispatch case, which re-expands
    * `gotoTailStmts(L)` -- the IDENTICAL list, containing the IDENTICAL inner
    * `goto L` -- forever: unbounded Scala recursion (a real `StackOverflowError`,
    * confirmed live crashing the exporter on the real corpus), because nothing
    * about `resolvedTailStmts`'s OWN termination argument (which is about the
    * SPLICE's own runtime control flow, not about how many times the EXPORTER
    * re-visits the same static node) bounds this.
    *
    * `expandingGotoLabels` tracks exactly this: before expanding `L`, add it
    * here; after, remove it. If `L` is already present when the dispatch is
    * about to expand it again, the correct answer is the SAME one `stmt()`
    * already gives an unrecognized `goto` -- an honest `control:GOTO` hole --
    * not a guess, and not a crash. This never fires for the acyclic case (the
    * ordinary "several labels funnel into one shared, non-self-referential
    * cleanup" pattern this whole feature targets), since no label there is
    * ever mid-expansion when reached again. */
  var expandingGotoLabels: Set[String] = Set.empty

  /** C and C++ specifically, as opposed to the whole `cLike` *dialect* family (which
    * includes Java, Go, JS, TS and Kotlin). The constructor spelling `Cls::Cls`, the
    * implicit `this`, and stack object construction are C++ facts, not `cLike` facts. */
  var cppFile         = false
  /** `010-reach-90pct-hole-free`: is a single-quoted literal in THIS file a numeric
    * character/rune constant (C/C++/Java/Kotlin/Go: `'x'` is an integer, its codepoint)
    * rather than an alternative string-quoting style (JS/TS: `'x'` and `"x"` are the
    * SAME type, both `str`)? Deliberately narrower than `cLikeFile` -- confirmed live,
    * this session, that `expr`'s literal dispatch had no distinct case for a bare
    * single-quoted literal at all: it fell through to the generic `c.headOption.exists(ch
    * => ch == '"' || ch == '\'') => str` case, silently treating `'x'` as the STRING
    * `"x"` on every `cLikeFile` language, JS/TS correctly included but C/C++/Java/
    * Kotlin/Go all WRONG. `*p == 'x'` (`strByte` returns the byte's own INTEGER value)
    * then compares an int against a str, which `Val.beq` never treats as equal --
    * silently, permanently false, with no hole anywhere marking it: a `char`-comparison
    * loop that "translates" cleanly and always computes the wrong answer, exactly the
    * "well-typed, hole-free, silently wrong" failure class Constitution Principle III
    * exists to catch. Confirmed live via direct `applyFunc` execution: a byte-counting
    * loop compiled with ZERO holes and returned 0 for every input. */
  var charLiteralIsNumeric = false
  // The source file of the method being translated. `import` is resolved relative to it.
  var currentFile     = ""
  val pythonLineCache = collection.mutable.Map.empty[String, Option[Array[String]]]
  /** pysrc2cpg columns count UTF-16 code units; Python AST columns count UTF-8 bytes.
    * Convert the original source prefix, including astral characters, without trying
    * alternative keys that could borrow a neighbouring expression's metadata. */
  def pythonSourceKey(file: String, line: Int, column: Int): Option[String] = for {
    lines <- pythonLineCache.getOrElseUpdate(file, fileText(file).map(_.split("\\r\\n|\\n|\\r", -1)))
    text <- lines.lift(line - 1)
    offset = column - 1
    if offset >= 0 && offset <= text.length
    if !(offset > 0 && offset < text.length &&
         Character.isHighSurrogate(text.charAt(offset - 1)) && Character.isLowSurrogate(text.charAt(offset)))
    bytes = text.substring(0, offset).getBytes(java.nio.charset.StandardCharsets.UTF_8).length
  } yield s"$line:${bytes + 1}"

  def pythonSourceInfo(node: AstNode, table: String): Option[ujson.Value] = for {
    info <- pythonHandlers(currentFile)
    line <- node.lineNumber
    column <- node.columnNumber
    key <- pythonSourceKey(currentFile, line, column)
    value <- info(table).obj.get(key)
  } yield value

  // Defaults require function-object state which Core does not yet represent.
  // Other parameter kinds and required arguments are carried into Func below.
  // Source metadata is authoritative; missing or ambiguous metadata cannot mean
  // an ordinary signature. Synthetic frontend methods have no source signature.
  def pythonSignatureInfo(m: Method): Option[ujson.Value] = for {
    source <- pythonHandlers(m.filename)
    line <- m.lineNumber
    column <- m.columnNumber
    key <- pythonSourceKey(m.filename, line, column)
    signature <- source("signatures").obj.get(key)
    if signature("name").str == (if (m.name.startsWith("<lambda>")) "lambda" else m.name)
  } yield signature

  /** Is `f` the name of a `@property` in the file being translated?
    *
    * Core has no descriptor protocol: `c.currsize` lowers to a field read, the field
    * does not exist because the getter is a method, and `evalExpr` answers `unit` for a
    * missing field on an ordinary object -- silently, with no hole. Against CPython,
    * `c.currsize` is `1` and Core's is `unit`, and nothing marks the difference. Holing
    * the access is strictly better than computing with `unit`; it costs coverage and
    * buys back the guarantee the ledger is supposed to give.
    *
    * Conservative by name, not by receiver type: if any class in the file defines a
    * property called `f`, every `_.f` in that file holes. Over-holing is the safe
    * direction, and Python attribute access is not statically resolvable in general. */
  def isPythonProperty(f: String): Boolean =
    // Only the properties Core CANNOT dispatch to still hole: `x = property(getx)` at
    // class level, or `@property` stacked with another decorator. A plain decorated
    // getter is now in `Program.properties`, and `evalExpr` runs it on a field miss.
    pythonHandlers(currentFile)
      .exists(_("propertiesUnmodelled").arr.exists(_.str == f))

  def pythonSignatureGap(m: Method): Option[String] = {
    if (!m.filename.toLowerCase.endsWith(".py") ||
        (m.name.startsWith("<") && !m.name.startsWith("<lambda>"))) None
    else {
      pythonSignatureInfo(m) match {
        case None => Some("call:python-signature-metadata")
        // `typing.overload`'s dummy takes `*args, **kwds` and raises: the stub's own
        // defaults (`...`, usually) are never evaluated for a call, so they are no gap.
        case Some(s) if s.obj.get("overloadStub").exists(_.bool) => None
        case Some(s) if s("defaults").bool => Some("call:python-defaults")
        case _ => None
      }
    }
  }

  // Defaults run when a function value is CREATED, even when it is never called.
  // Refusing only the callee body would silently skip default effects/exceptions.
  def pythonDefinitionGap(m: MethodRef): Option[String] =
    methodByName.get(m.methodFullName).flatMap(pythonSignatureGap).flatMap {
      case "call:python-defaults" => Some("function:python-default-evaluation")
      case "call:python-signature-metadata" => Some("function:python-signature-metadata")
      case _ => None
    }

  // ---- decorators applied at definition time --------------------------------
  //
  // Language Reference §8.7 (Function definitions): "The evaluation of this decorator
  // expression happens when the function is defined, in the scope that contains the
  // function definition. The result must be a callable, which is invoked with the
  // function object as the only argument. The returned value is bound to the function
  // name instead of the function object. Multiple decorators are applied in nested
  // fashion": `@f1(arg) @f2 def func(): pass` is roughly `func = f1(arg)(f2(func))`.
  // Joern already emits exactly that nesting in the defining scope (`inc = twice(def
  // inc)`), and `Expr.callValue` evaluates the callee before its argument -- so the
  // decorator expressions evaluate top-down, the function object is created, and the
  // applications run bottom-up, which is CPython's order.
  //
  // What this adds is the separation of two things the source spells with one name:
  //
  //  * the RAW body, the function object the decorators receive, exported under
  //    `<name><undecorated>` so no static or suffix resolution of `<name>` can reach it
  //    and bypass the decorators; it is a plain function (a decorated method's `self`
  //    is an ordinary first parameter, as it is for the function object in CPython);
  //  * the SOURCE ENTRY `<name>`, whose value is whatever the decorators returned. For a
  //    module-level function or a method of a module-level class it is an auxiliary
  //    forwarding function (`decoratedEntries`) that reads the rebound binding at call
  //    time -- the module attribute, or the instance attribute -- so oracle entry
  //    points and specs that address `<name>` see the decorated behaviour.
  //
  // A decorator from outside the program is NOT applied: its meaning is unknown, and
  // the definition keeps `decorator:external:<name>` (Milestone 3: contracts).

  /** The first decorator of `signature` that is not the program's own, or `<expr>`. */
  def pythonExternalDecorator(signature: ujson.Value): Option[String] =
    signature.obj.get("decoratorNames").map(_.arr.map(_.str).toList).getOrElse(Nil).find { d =>
      val root = d.split('.').last
      d == "<expr>" ||
        !(methodByName.keys.exists(_.endsWith("." + root)) || classByFullName.keys.exists(_.endsWith("." + root)))
    }

  /** CPG full names of the definitions whose (in-program) decorators are applied at
    * definition time, and whose raw body is therefore exported under its own name. */
  lazy val decoratedApplied: Set[String] = allMethods.filter { m =>
    m.filename.toLowerCase.endsWith(".py") && !m.name.startsWith("<") &&
      pythonSignatureInfo(m).exists { signature =>
        signature("decorated").bool &&
          !signature.obj.get("overloadStub").exists(_.bool) &&
          pythonExternalDecorator(signature).isEmpty &&
          signature.obj.get("decoratorRefusal").forall(_ == ujson.Null)
      }
  }.map(_.fullName).toSet

  /** The raw body's exported name: never a source spelling, and `differential.py`'s
    * `classify` skips `<`-names, so it is reached only through `undecoratedOf`. */
  def rawBodyName(full: String): String = mangledFullName(full) + "<undecorated>"

  /** The binding a decorated definition's source entry forwards to, when there is one:
    * `Left(attribute)` of its module, or `Right(attribute)` of a module-level class. A
    * definition nested in a function has no stable binding to forward to. */
  def decoratedBinding(m: Method): Option[Either[String, String]] = {
    val mod = m.filename + ":<module>"
    val rest = m.fullName.stripPrefix(mod + ".")
    if (!m.fullName.startsWith(mod + ".") || rest.contains('<')) None
    else rest.split('.').toList match {
      case name :: Nil => Some(Left(name))
      case cls :: name :: Nil if classByFullName.contains(mod + "." + cls) =>
        Some(Right(mangleName(name, Some(cls))))
      case _ => None
    }
  }

  /** The forwarding source entry of a decorated definition: `(*a, **k)` passed through
    * to the value the decorators bound, read when the entry is called. */
  def decoratedEntry(m: Method, binding: Either[String, String]): ujson.Obj = {
    val args = "<decorated:args>"
    val kwargs = "<decorated:kwargs>"
    val (callee, isMethod) = binding match {
      case Left(name) =>
        (ujson.Obj("k" -> "field", "a" -> moduleRef(m.filename + ":<module>"), "f" -> name), false)
      case Right(name) =>
        (ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> "self"), "f" -> name), true)
    }
    ujson.Obj(
      "name" -> mangledFullName(m.fullName), "file" -> m.filename, "sourceName" -> m.name,
      "params" -> ujson.Arr(args, kwargs), "vararg" -> args, "kwarg" -> kwargs,
      "pythonSignature" -> ujson.Obj("positionalOnly" -> ujson.Arr(), "keywordOnly" -> ujson.Arr(),
        "required" -> ujson.Arr(), "isMethod" -> isMethod),
      "decoratedEntryOf" -> rawBodyName(m.fullName),
      "body" -> ujson.Obj("k" -> "ret", "e" -> ujson.Obj("k" -> "callV", "f" -> callee,
        "args" -> ujson.Arr(ujson.Obj("k" -> "starred", "a" -> ujson.Obj("k" -> "name", "v" -> args)),
                            ujson.Obj("k" -> "dstarred", "a" -> ujson.Obj("k" -> "name", "v" -> kwargs))))))
  }

  /** Is `n` the function object handed to an applied decorator -- the raw definition,
    * or an inner decorator's application of it? */
  def isAppliedDecoratorOperand(n: AstNode): Boolean = n match {
    case r: MethodRef => decoratedApplied.contains(r.methodFullName)
    case c: Call =>
      val ks = kidsOf(c)
      !callName(c).startsWith("<operator>") && ks.exists(aidx(_) == -1) &&
        ks.count(k => aidx(k) >= 1) == 1 && !ks.exists(isKeywordArg) &&
        ks.find(aidx(_) == 1).exists(isAppliedDecoratorOperand)
    case _ => false
  }

  /** The decorator applications a class body performs, as writes of the class
    * attributes they bind (`ClassAttribute.stored`, key `<classattr><method>`), for the
    * `Cls.<body>()` call that evaluates a module-level class body. Only direct
    * `name = d(...(def name))` statements of the body, whose raw definition is an
    * applied decorator's operand (`decoratedApplied`: every decorator is the program's
    * own and the extractor found no class-local name in any decorator expression, so
    * reading them in the module scope reads what the class body would). */
  def classBodyDecorations(c: Call): List[ujson.Obj] =
    kidsOf(c).collectFirst { case r: MethodRef if r.methodFullName.endsWith(".<body>") => r.methodFullName }
      .flatMap(methodByName.get).toList.flatMap { body =>
        val owner = body.fullName.stripSuffix(".<body>")
        def raw(n: AstNode): Option[MethodRef] = n match {
          case r: MethodRef => Some(r)
          case d: Call => kidsOf(d).find(aidx(_) == 1).flatMap(raw)
          case _ => None
        }
        kidsOf(body.body).collect {
          case a: Call if callName(a) == "<operator>.assignment" => kidsOf(a)
        }.collect {
          case (_: Identifier) :: (rhs: Call) :: Nil if isAppliedDecoratorOperand(rhs) &&
              raw(rhs).exists(r => r.methodFullName.startsWith(owner + ".") &&
                                   !r.methodFullName.drop(owner.length + 1).contains('.')) =>
            ujson.Obj("k" -> "setGlobal", "x" -> ("<classattr>" + raw(rhs).get.methodFullName),
                      "e" -> expr(rhs))
        }
      }

  var currentReturnType = ""
  /** `t -> (receiver, method)` for every `t = r.m` in the method being translated, where
    * `r` is a plain identifier. The Python frontend's `with` lowering binds the context
    * manager's `__enter__`/`__exit__` this way and then calls the *temporary*, which
    * leaves a call with no name at all. See `boundMethodCall`. */
  var boundMethods    = Map.empty[String, (String, String)]
  /** Receiver name -> attribute names read off it anywhere in the method being
    * translated. Corroborates the second form of `boundMethodCall`. */
  var attrsOf         = Map.empty[String, Set[String]]

  /** Static evidence that an operand is a C string/array-of-char. Joern's C frontend
    * types both `char *s` and `"abc"` as `char*`, including on literals. */
  /** The type Joern *wrote on the node*, which for C is very often `ANY`. */
  def nodeType(x: AstNode): String = x match {
    case c: Call              => c.typeFullName
    case i: Identifier        => i.typeFullName
    case l: Literal           => l.typeFullName
    case p: MethodParameterIn => p.typeFullName
    case t: TypeRef           => t.typeFullName
    case _                    => ""
  }

  /** Declared types of the locals and parameters of the method being translated. */
  var localTypes = Map.empty[String, String]
  // c2cpg can omit the TypeDecl members for a struct defined inside a method.
  // Keep recovered fields on the declaring variable, never on a global tag name.
  var inlineStructFields = Map.empty[String, List[(String, String)]]

  /** `009-reduce-remaining-holes-4`: names of the method's OWN genuine locals and
    * parameters -- unlike `localTypes` (immediately above), this deliberately
    * EXCLUDES a `Local` node whose `closureBindingId` is set. Found live, while
    * chasing the `isGlobalWrite` bug just below: Joern's C frontend represents a
    * function's reference to an OUTER-SCOPE (file-scope global) variable as a
    * `Local` node in the REFERENCING method's own `m.local.l`, distinguished from
    * a genuine local ONLY by carrying a `closureBindingId` (confirmed live:
    * `bump()`'s own `m.local.l` contains `n` with `closureBindingId =
    * Some("GlobalCheck.c:bump:n")`, even though `n` is declared nowhere inside
    * `bump` at all) -- almost certainly the SAME machinery Joern uses to model a
    * genuine closure capturing an outer variable in a language that has closures,
    * reused for C's own (keyword-free) file-scope access. `localTypes` itself is
    * left as-is (it is a whole-program`declared types` map used for type
    * RECOVERY, where including a global's own already-correct type causes no
    * harm), but `isGlobalWrite` needs the STRICTER distinction: whether `name` is
    * a local Joern invented to represent an outer reference vs. one this method
    * actually owns. */
  var genuineLocalNames = Set.empty[String]

  /** Names this method selects a field off with `.`, and names it selects one off with
    * `->`. C's two spellings are a *syntactic* proof of what the name holds: `x.f`
    * cannot be written unless `x` is an aggregate, and `p->f` cannot be written unless
    * `p` is a pointer. Nothing else in the CPG says this as reliably — Joern's C frontend
    * leaves 2,848 of `lib/`'s address-taken identifiers typed `ANY` and absent from the
    * LOCAL table — and it is derived from the code rather than from type recovery, so it
    * cannot be defeated by a missing header. */
  var valueReceivers = Set.empty[String]
  var ptrReceivers   = Set.empty[String]

  /** `003-box-address-taken-locals`: names of every local/parameter of the method
    * being translated whose address is taken anywhere in its body, restricted to the
    * "local" shape (see `addrShape`) and excluding the already-handled aggregate
    * identity case -- see `boxableName` below for the exact eligibility predicate.
    * Populated once per `emit(m, isModule)` call and reset after, matching every
    * other per-method `var` in this file (`moduleScope`, `declaredGlobals`, etc.).
    * A name in this set has every plain read/write/address-of reference to it,
    * anywhere in the method, routed through a boxed heap cell instead of an ordinary
    * binding (`expr`'s `Identifier`/`MethodParameterIn` cases, `assignTo`, `incrStmt`,
    * and the `<operator>.addressOf` case in `callExpr`). */
  var boxedLocals = Set.empty[String]

  /** Names this method reads and writes through a box that SOMEONE ELSE allocated: the
    * `nonlocal` targets of a Python closure. Same `Expr.field`/`Stmt.setField` treatment
    * as `boxedLocals`, and deliberately NOT part of `prologues` -- allocating here would
    * rebind the name to a fresh box and destroy the very alias the box exists to create.
    * Same shape as `closedOutParams`, for the same reason. */
  var capturedBoxes = Set.empty[String]

  /** Read/written through a box, whoever allocated it. */
  def isBoxed(nm: String): Boolean = boxedLocals.contains(nm) || capturedBoxes.contains(nm)

  /** `003-box-address-taken-locals`: `pointerLocalName -> boxedLocalName`, for a
    * pointer-typed local that is PROVABLY, syntactically, an alias of one specific
    * boxed local for its entire lifetime in this method -- i.e. `p = &n` is the ONLY
    * assignment to `p` anywhere in the method (mirroring this file's own
    * `boundMethods` precedent: a name is trusted as "the" binding only when the
    * function assigns it in exactly one place -- see `emit` for the computation).
    *
    * This is what makes `*p`/`*p = v` translatable without a general points-to
    * analysis: `<operator>.indirection`'s operand is almost never the boxed name
    * itself (`&n` is usually assigned to a separate pointer variable `p`, then
    * dereferenced through `p`, not written as the redundant `*(&n)`), so the
    * indirection sites (`callExpr`'s `<operator>.indirection` case, and the matching
    * write case in `assignTo`) resolve through THIS map, not through `boxedLocals`
    * directly. A `p` reassigned to anything else anywhere in the method -- including
    * to a different boxed local's address -- is deliberately EXCLUDED (not merely
    * approximated): the "exactly one assignment, and it is this shape" requirement is
    * stronger than `boundMethods`'s own "exactly one ADDRESS-OF-shaped assignment"
    * check, because a `p` that is later repointed elsewhere and then dereferenced
    * must fall through to today's hole, not silently keep reading `n`'s box -- the
    * exact silent-wrong failure mode Constitution Principle III forbids. */
  var ptrAliases = Map.empty[String, String]

  /** `003-box-address-taken-locals`, Increment B: names of parameters of THIS method
    * that are dereferenced (`*p`/`*p = v`) and have been verified, across the WHOLE
    * analyzed program, to satisfy FR-006's closed-call-site precondition
    * (`closedOutParam` below) -- so `p` itself, not some OTHER name it aliases,
    * already directly holds the caller's `Val.ref` and can be read/written through
    * `Expr.field`/`Stmt.setField` with no `boxNew` prologue of its own (unlike a
    * boxed local/parameter, `p`'s VALUE, not `p`'s identity, is the thing that was
    * boxed -- by the CALLER's own boxing of the local whose address it passed).
    * Disjoint from `boxedLocals` by construction (a parameter whose OWN address is
    * taken within this method is Increment A's parameter-boxing case, not this one).
    * Populated once per `emit` call and reset after, matching every other per-method
    * `var` in this file. */
  var closedOutParams = Set.empty[String]

  /** `004-function-pointer-tracking`: `varName -> resolvedFunctionName`, for every
    * local/parameter of THIS method that is assigned a known, non-capturing,
    * in-program function or method value in exactly one place in the entire method
    * (whole-function single-assignment, mirroring `003-box-address-taken-locals`'s
    * own `ptrAliases` precedent exactly, applied to a different value shape -- a
    * function reference instead of an address-of-a-local). `resolvedFunctionName` is
    * already in the exact form `fnValue`/`mangledFullName` would use for a direct
    * call, so a `pointerCall` resolved through this map renders byte-identical to
    * what the exporter would already emit for a source-level direct call to that
    * function. Populated once per `emit` call and reset after, matching every other
    * per-method `var` in this file. */
  var fnPtrVars = Map.empty[String, String]

  /** `006-reduce-remaining-holes`, Story 5: array-typed locals of THIS method
    * admitted under the scope boundary (research.md §5.3, generalising `003`'s
    * Increment A from scalars to aggregates) -- `name -> element count`. A name
    * here gets an unconditional `boxFields` allocation prologue (one field per
    * element, decimal-string-keyed) and every `a[i]`/`&a[i]`/bare-`a`-as-pointer
    * site is rewritten through it. Populated once per `emit` call and reset after,
    * matching every other per-method `var` in this file. */
  var boxedArrays = Map.empty[String, Int]

  /** `006-reduce-remaining-holes`, Story 5: struct-typed locals of THIS method
    * admitted under the same scope boundary -- `name -> member-name list`. Also
    * closes research.md §5.1's latent gap (a plain struct local that looked
    * hole-free but silently depended on a `setField` special case that did not
    * cover it) for every struct this admits, as a structural consequence of the
    * unconditional prologue. */
  var boxedStructs = Map.empty[String, List[String]]

  /** `009-reduce-remaining-holes-4`: `boxedStructs` name -> {array-typed member
    * name -> resolved size}, for structs whose array-typed member(s) need a
    * NESTED sub-array box in the prologue instead of a bare `unit` -- see the
    * doc comment at this var's own population site (`emit`) for the full
    * reasoning and the parameter-vs-local scope boundary. */
  var boxedStructArrayMembers = Map.empty[String, Map[String, Int]]

  /** `006-reduce-remaining-holes`, Story 5: plain (unboxed) pointer-typed locals
    * PROVABLY, for their whole lifetime in this method, holding an interior
    * pointer VALUE -- `p = &a[i]`, `p = &s.f`, or `p = a` (array-to-pointer decay),
    * as the ONLY assignment to `p` anywhere in the method (mirroring `ptrAliases`'s
    * own whole-function single-assignment discipline). Unlike `ptrAliases`, no
    * resolution target is needed: `p` itself already holds the `Val.iref` value
    * directly (an interior pointer is a VALUE, not a box), so `*p`/`*p = v`/`p++`
    * read/write/bump `p`'s own binding via `derefIref`/`setDerefIref`/ordinary
    * `binop` arithmetic (`applyBinop`'s new `Val.iref` arms) -- no allocation of
    * any kind for `p`. */
  var ptrIrefNames = Set.empty[String]

  /** `010-reach-90pct-hole-free`: WHOLE-PROGRAM, method-fullName -> its own
    * `ptrIrefNames` set from the MOST RECENT completed `emit` pass over it --
    * unlike every other per-method `var` in this file, this one is
    * deliberately NEVER reset between `emit` calls: it is the accumulated
    * memory the driver's own repeated whole-program "priming" passes rely on
    * to let `wideClosedIrefParam` (just above `closedIrefOutParam`) see
    * ANOTHER function's already-established tracked names when deciding
    * whether ITS OWN parameter may be trusted -- see that function's own doc
    * comment for the full cross-function argument. Read-only from every
    * consumer's perspective except `emit`'s own single write (one entry,
    * for `m.fullName`, each time `emit(m, ...)` runs) right after `ptrIrefNames`
    * itself is computed. */
  var irefNamesByMethod = Map.empty[String, Set[String]]

  /** `010-reach-90pct-hole-free`: holds `computeClosedIrefOutParamViaVtableTransitive`'s
    * most recently computed result -- see that `def`'s own doc comment for why
    * this is a `var` explicitly recomputed by the driver once per whole-
    * program pass, not a `lazy val`. Starts empty; the first (priming) pass
    * naturally finds nothing through it, exactly like `irefNamesByMethod`
    * itself starting empty does. */
  var closedIrefOutParamViaVtableTransitive: Set[(String, Int)] = Set.empty

  /** `010-reach-90pct-hole-free`: SQLite's own small, well-documented memory-
    * allocation API surface, mapped to the 0-based position (in `kidsOf`'s own
    * left-to-right order) of the argument carrying the BYTE COUNT of the buffer
    * being allocated. Deliberately a closed, explicit allowlist rather than
    * "any unresolved call" -- there is no way to tell, from an ARBITRARY external
    * call site alone, which argument (if any) is a length, and guessing wrong
    * would silently allocate a buffer of the wrong size, exactly the "well-typed
    * but wrong" failure mode this whole project exists to refuse. An allocator
    * this table does not list simply keeps its existing hole -- the safe default,
    * matching every other unlisted-name fallback in this file (`cStringUnsafe`,
    * `modelDependentNames`, ...). Motivates `ptrIrefAllocNames`/`Expr.boxArray`
    * just below: `zOut = sqlite3DbMallocRaw(pMem->db, len); ...; *zOut++ = byte;`
    * (`sqlite3VdbeMemTranslate`, live on the real corpus) needs a buffer whose
    * SIZE the exporter can never know until the program runs -- `boxArray`'s own
    * doc comment (`Syntax.lean`) has the full reasoning for why that needs a new
    * primitive rather than reusing `boxFieldsRange`'s existing (compile-time-N)
    * mechanism. */
  val knownAllocators = Map(
    "sqlite3_malloc"        -> 0,
    "sqlite3_malloc64"      -> 0,
    "sqlite3DbMallocRaw"    -> 1,
    "sqlite3DbMallocRawNN"  -> 1,
    "sqlite3DbMallocZero"   -> 1,
    "contextMalloc"         -> 1,
    "malloc"                -> 0
  )

  /** `010-reach-90pct-hole-free`: per-method, a local whose ONE defining
    * assignment is `t = knownAllocator(...)` -- name -> the length ARGUMENT node
    * (not yet evaluated; translated via `expr()` at the actual assignment site,
    * same as every other RHS in this file). Consumed at `assignTo`'s own
    * bare-identifier dispatch (see its doc comment there) to translate `t`'s
    * defining assignment as `Expr.irefIndex (Expr.boxArray lenExpr) 0` instead of
    * the ordinary external-call translation (which would otherwise dynamically
    * hole `t` outright, per Core's own "an unresolved call is never executed"
    * semantics -- exactly the reasoning already relied on elsewhere this session
    * for why an external call site itself is always safe to leave holing, just
    * turned around: here `t`'s OWN name must NOT inherit that hole, since it is
    * this project's own translation choosing the allocation shape, not a real
    * external call whose behavior is unknown). Every such name also joins
    * `ptrIrefNames` itself (below) so `*t`/`t[i]`/`t++`/`*t = v` all resolve via
    * the SAME already-proven interior-pointer machinery arrays already use --
    * this map exists ONLY to special-case the one DEFINING statement itself. */
  var ptrIrefAllocNames = Map.empty[String, AstNode]

  /** `009-reduce-remaining-holes-4`: `const char *z` parameters walked as a BYTE
    * CURSOR -- `*z`, `z++`/`z--`/`z += n`/`z -= n`, and a bare `z == 0`/`z != 0` null
    * check, and NOTHING else anywhere in the method (no plain `=` reassignment, no
    * address-of, no field/index-access receiver use, and never passed as a bare
    * argument to another call). SQLite's dominant string-scanning idiom
    * (`identLength`'s own `for(n=0; *z; n++, z++)`, `parseYyyyMmDd`'s `zDate++`/
    * `zDate += 10`) has no representation under the file's existing char*-as-`Val.str`
    * convention, because a byte cursor needs to advance independently of the
    * string's own (immutable) content.
    *
    * Represented WITHOUT touching `z`'s own binding at all: `z` keeps holding the
    * ORIGINAL `Val.str` parameter value, unchanged, for the method's whole lifetime
    * (so a bare `z == 0`/`z != 0` null check anywhere in the method keeps working via
    * the EXISTING, untouched null-check machinery), and a fresh synthetic local
    * `<name>$off` (a `$`-prefixed suffix, unspellable in C source, so it can never
    * collide with a real name) tracks the current byte position, initialized to `0`
    * by this method's own prologue. `*z` reads `Expr.strByte z z$off`
    * (`Autoform.Lang.Core.Syntax`'s new constructor, built and Lean-verified this
    * session specifically for this); `z++`/`z += n` become ordinary integer
    * arithmetic on `z$off`, needing no Core semantics at all beyond what every other
    * integer local already has.
    *
    * Deliberately excludes the "dual use" case -- a `char*` passed whole to another
    * function (`strcmp(z, ...)`) part-way through being walked -- by disqualifying a
    * parameter outright the moment it appears in ANY shape besides the ones named
    * above: `strCursorEligible`'s own doc comment has the exact accounting. This is
    * conservative BY CONSTRUCTION, not by estimation: a parameter this cannot fully
    * account for every occurrence of falls through to the existing (unchanged)
    * `cstr:pointer-arith`/`op:postIncrement:pointer`/... holes, never a guess. */
  var strCursorParams = Set.empty[String]

  /** `010-reach-90pct-hole-free` US4: for each name in `strCursorParams`, the plain
    * identifier its value ultimately traces back to -- a parameter is its own base
    * (it IS the original value, `$off` starts at 0); a local's base is whatever
    * plain name `cursorBaseAndOffset` resolved its one defining assignment's RHS
    * to (`p = zStr + 10;` -> base `"zStr"`, whether `zStr` is itself a parameter
    * cursor or an ordinary untracked name -- both shapes produce a `{"k":"name",
    * "v":X}` base object, and X is exactly what this map records). Two cursors
    * sharing the same base name are provably measuring offsets into the SAME
    * underlying string value, so their `$off`s are directly, soundly comparable --
    * see the `<`/`<=`/`>`/`>=`/`==`/`!=` case in `expr` below, the only consumer.
    * `None`/absent for a base that is not a plain name (a field access via
    * `asField`) -- conservative, not a new gap: comparisons involving that shape
    * simply fall through to the existing hole, exactly as before this feature. */
  var strCursorBase = Map.empty[String, String]

  /** `(owning type, member name) -> member type`, for the whole program.
    *
    * `007-reduce-remaining-holes-2`: Joern's C frontend emits multiple `TypeDecl`
    * nodes per struct when it parses the same declaration more than once across
    * translation contexts -- `AioFile`, `AioFile<duplicate>0`, `AioFile<duplicate>1`
    * -- and empirically (live-CPG-sampled on SQLite) the PLAIN, un-suffixed name is
    * often the one with ZERO members, while a `<duplicate>N` sibling carries the
    * real member list. A lookup here is always keyed by a USE SITE's own type
    * string (`bareType(staticTypeOf(receiver))`), which never itself contains a
    * `<duplicate>` suffix -- so without stripping it here first, the member-bearing
    * TypeDecl's data was simply never found, correct or not. Safe to strip
    * unconditionally: a member-EMPTY duplicate contributes no tuples to this map at
    * all (`td.member.l` is empty), so there is no risk of a real member list being
    * overwritten by an empty one after normalizing the key. */
  def stripDuplicateSuffix(name: String): String = name.replaceAll("""<duplicate>\d+$""", "")
  // A struct or union declared together with its first use (`struct _ht {..} *ht;`,
  // `union {..} u;`) keeps its MEMBERs as AST children only, so `td.member` alone misses them.
  def declaredMembers(td: TypeDecl): List[Member] =
    (td.member.l ++ td.astChildren.collect { case m: Member => m }.l).distinct
  lazy val memberTypes: Map[(String, String), String] = {
    val byFullName = cpg.typeDecl.l.flatMap { td =>
      declaredMembers(td).map(mm => (stripDuplicateSuffix(bareType(td.fullName)), mm.name) -> mm.typeFullName)
    }.toMap
    // A nested tag is filed as `Outer._ht` but used as plain `_ht` (C has one tag
    // namespace). Alias it only when exactly one nested declaration has that name and no
    // top-level declaration does; otherwise the lookup stays unanswered.
    val owners = byFullName.keys.map(_._1).toSet
    val alias = owners.filter(_.contains('.')).groupBy(o => o.substring(o.lastIndexOf('.') + 1))
      .collect { case (short, full) if full.size == 1 && !owners.contains(short) => full.head -> short }
    byFullName ++ byFullName.collect { case ((o, f), t) if alias.contains(o) => (alias(o), f) -> t }
  }

  /** The static type of an expression, **recovered from declarations when the node does
    * not carry one**.
    *
    * This is not a nicety. Measured on Linux `lib/`, 2,849 of 3,145 `&x` sites had
    * operand type `ANY` on the node — the C frontend simply does not propagate types onto
    * IDENTIFIER nodes — and `ANY` is the one answer that decides nothing: it cannot say
    * whether `&x` is the address of a struct (which Core represents, because a `Val.ref`
    * *is* an address) or the address of an `int` (which it does not). The declaration is
    * right there in the same method, on the LOCAL node, and the field's type is right
    * there on the owning TypeDecl's MEMBER.
    *
    * So the ledger's largest label was in large part a *type-recovery* gap masquerading
    * as a semantics gap. That is worth stating precisely, because the two have completely
    * different remedies and only one of them is expensive. */
  /** Whole-program: file-scope (`static` or plain global) C variable types, read
    * from the `Local`s Joern scopes to each file's own synthetic `<global>`
    * method. Confirmed live this session: `sqlite3SharedCacheList: BtShared*`,
    * `zMagicHeader: char[]`, and others resolve correctly there -- but
    * `localTypes` (`staticTypeOf`'s existing fallback below) is rebuilt PER
    * ORDINARY METHOD (`m.local.l`, which never includes a *different* method's
    * scope) and so never covers them, leaving a global's identifier no
    * whole-program alternative when the node's own `direct` type is `ANY`.
    *
    * `cpg.local` filtered by each Local's OWN `.method` back-edge, NOT
    * `cpg.method.name("<global>").local`'s forward traversal -- confirmed live,
    * this session, the two disagree: the forward direction found 468 globals,
    * the (correct) reverse direction 821, missing 353 real ones (`sqlite3Hooks`,
    * `sqlite3Autoext`, `mem0`, ...) including well-typed ones the forward
    * traversal had no excuse to drop. Not a hypothetical Joern quirk avoided on
    * principle: measured, and the reverse direction is the one this file now
    * uses everywhere it needs "every global", for exactly this reason.
    *
    * A global whose OWN `typeFullName` is one of Joern's generic anonymous-type
    * fallbacks (`struct`/`union`, no tag name to report) is rescued through a
    * SECOND path: Joern names an anonymous struct/union's synthesized `TypeDecl`
    * after the variable it is declared on, when that variable is the only thing
    * naming it. Confirmed live: `gMultiplex`'s own `Local.typeFullName` is the
    * bare word `struct`, but `cpg.typeDecl` has a real, member-bearing
    * `TypeDecl` named exactly `gMultiplex` (`pOrigVfs`, `sThisVfs`, ...) --
    * Joern recovered the full shape, it is just filed under the variable's own
    * name rather than a (nonexistent) tag name. Gated on a non-empty member
    * list, matching `structTypeDeclOf`'s own "skip a forward-only declaration"
    * discipline, so a global that is genuinely just an opaque anonymous blob
    * with no member evidence anywhere stays unresolved rather than guessed.
    *
    * Same "every declaration agrees, or it is not trusted at all" discipline
    * `typeAliases`'s own `byShort` map already uses for an ambiguous short name:
    * two unrelated `static`s in different files sharing a name (`state`, `buf`,
    * ...) are common in C, and are excluded here exactly like a same-named
    * `using` alias with two different targets is excluded there. Consulted only
    * as `staticTypeOf`'s LAST resort, after `localTypes` -- ordinary C scoping (a
    * local/parameter shadows a same-named global) is what that ordering already
    * encodes, unchanged. */
  lazy val globalTypes: Map[String, String] = {
    val anonymous = Set("struct", "union", "")
    // `009-reduce-remaining-holes-4`: `stripDuplicateSuffix`, the same fix
    // `aggregateNames` needed this same push (its own doc comment has the full
    // report) -- a member-bearing `TypeDecl` can be named `Foo<duplicate>N`
    // while every real declaration in the program spells the tag `Foo`.
    val namedTypeDeclsWithMembers: Set[String] =
      cpg.typeDecl.filter(_.member.nonEmpty).filterNot(isEnumDecl).map(td => stripDuplicateSuffix(td.name)).toSet
    cpg.local.l
      .filter(_.method.name.headOption.contains("<global>"))
      .flatMap { l =>
        if (l.typeFullName.nonEmpty && l.typeFullName != "ANY" && !anonymous.contains(l.typeFullName))
          Some(l.name -> l.typeFullName)
        else if (namedTypeDeclsWithMembers.contains(l.name))
          Some(l.name -> l.name)
        else None
      }
      .groupBy(_._1)
      .collect { case (nm, entries) if entries.map(_._2).distinct.size == 1 =>
        nm -> entries.head._2 }
  }

  /** `009-reduce-remaining-holes-4`: a REAL, silent-wrong bug, found while
    * investigating an unrelated `control:GOTO` question and confirmed live via
    * `lake env lean` (`bump()`/`getN()` in a two-function fixture: `getN()`
    * still read `0` after `bump()` ran `n = n + 1;`). Every one of `assignTo`'s
    * four call sites decided `setGlobal` vs. plain `assign` with `moduleScope ||
    * declaredGlobals.contains(name)` -- `declaredGlobals` is populated ONLY from
    * Python's own `global x` statement (`globalDeclNames`, above), which C has
    * no equivalent of: a C function reads and writes a file-scope variable by
    * ORDINARY, keyword-free scoping. So for C, this condition was `false` for
    * EVERY identifier assignment inside an ordinary (non-`<global>`) function,
    * regardless of whether that name was a genuine local or a real file-scope
    * global -- `n = n + 1;` inside `bump()` silently became a LOCAL env write,
    * discarded the moment `bump()` returned, never touching the actual global
    * heap object at all. The READ side has no matching bug: `expr`'s own
    * `Identifier` case emits a plain `Expr.name`, uniform for local and global
    * alike, and `evalExpr`'s own `.name` case (Semantics.lean) already
    * correctly checks the local `Env` first and falls back to the globals heap
    * object -- so a read of an untouched global was never wrong, only a WRITE
    * back to one. `globalTypes`, just above, is the exact whole-program
    * "recognized real C file-scope global" set this needs (every `Local` whose
    * OWN `.method.name` is the synthetic `<global>` pseudo-method): a name in
    * it, that is NOT ALSO a genuine local/parameter of the method being
    * translated right now (`localTypes` -- ordinary C scoping means a
    * same-named local/parameter always shadows a global, exactly the order
    * `staticTypeOf`'s own `Identifier` case already applies for READS), can
    * only be a real global write. Deliberately conservative: a C global this
    * whole-program scan could not confidently resolve (an ambiguous multiply-
    * declared name, `globalTypes`'s own doc comment has the exact exclusion)
    * is left exactly as broken as before this fix -- never guessed at more
    * broadly, matching every other whole-program recognition in this file. */
  def isGlobalWrite(name: String): Boolean =
    moduleScope || declaredGlobals.contains(name) ||
    (cLikeFile && !genuineLocalNames.contains(name) &&
      (globalTypes.contains(name) || (plainCFile && globalFacts.contains(name))))

  /** `joernTypeOf`, and where Joern has nothing, the C compiler's own type of the same
    * expression (`layout/types.json`). It never overrides a type Joern does give; an
    * unanswered site is written to `factRequests`. */
  def staticTypeOf(x: AstNode): String = {
    val t = joernTypeOf(x)
    if (t.nonEmpty && t != "ANY") t else clangType(x).getOrElse(t)
  }

  // A field name (`base` in `p->base`) is not an expression: asking about it could pick up
  // the type of a variable spelled the same on that line.
  def clangType(x: AstNode): Option[String] = if (x.isInstanceOf[FieldIdentifier]) None
  else exprSite(x).flatMap { case (line, code) =>
    val known = exprTypeFact(x)
    if (known.isEmpty) x match {
      case e: Expression => factRequests += (("exprType", Option(currentFile).getOrElse(""), line, e.code))
      case _             =>
    }
    known
  }

  def joernTypeOf(x: AstNode): String = {
    val direct = nodeType(x)
    if (direct.nonEmpty && direct != "ANY") direct
    else x match {
      case i: Identifier => localTypes.getOrElse(i.name, globalTypes.getOrElse(i.name, direct))
      case c: Call if fieldOps.contains(callName(c)) =>
        asField(c).flatMap { case (r, f) =>
          // `p->f` and `o.f` are one node kind here, so strip any pointer depth off the
          // receiver's type before looking the member up on the owning declaration.
          val owner = bareType(staticTypeOf(r)).reverse.dropWhile(_ == '*').reverse
          r match {
            case i: Identifier if inlineStructFields.contains(i.name) =>
              inlineStructFields(i.name).find(_._1 == f).map(_._2)
            case _ => memberTypes.get((owner, f)).orElse {
              // `p->u.aHash`: `u`'s own type is just `union`/`struct`; its members are
              // filed under `<Owner>.u`.
              if (owner != "union" && owner != "struct") None
              else r match {
                case inner: Call if fieldOps.contains(callName(inner)) =>
                  asField(inner).flatMap { case (r2, f2) =>
                    val outer = bareType(staticTypeOf(r2)).reverse.dropWhile(_ == '*').reverse
                    memberTypes.get((outer + "." + f2, f))
                  }
                case _ => None
              }
            }
          }
        }.getOrElse(direct)
      // `*p` has the type `p` points to.
      case c: Call if callName(c) == "<operator>.indirection" =>
        kidsOf(c) match {
          case k :: Nil =>
            val t = bareType(staticTypeOf(k))
            if (t.endsWith("*")) t.dropRight(1) else direct
          case _ => direct
        }
      // `007-reduce-remaining-holes-2`: `a[i]` has the type `a`'s own elements are --
      // Joern does not always propagate this onto the index-access node itself (live-
      // CPG-sampled on SQLite: 1,763 of 2,933 `&a[i]:unknown-type` sites have a
      // perfectly resolved RECEIVER type -- `char**`, `int*`, `Foo[]` -- with only the
      // index EXPRESSION's own type left unresolved), so it is derived here from the
      // receiver the same way `<operator>.indirection` above derives `*p`'s type from
      // `p`'s: strip one level of `*`, or one `[N]`/`[]` array dimension.
      case c: Call if indexOps.contains(callName(c)) =>
        asIndex(c) match {
          case Some((r, _)) =>
            val t = bareType(staticTypeOf(r))
            if (t.endsWith("*")) t.dropRight(1)
            // Inlined rather than reusing `arrayShape` (defined later in this file):
            // referencing that `val` from this earlier `def` is a genuine forward-
            // reference error in this file's script-object compilation, not merely a
            // style choice -- confirmed by trying it first.
            else """^(.+)\[\d*\]$""".r.findFirstMatchIn(t)
              // a one-dimensional array whose bound is a constant expression (`u32[(512/4)]`)
              .orElse("""^([^\[\]]+)\[[^\[\]]*\]$""".r.findFirstMatchIn(t)) match {
              case Some(m) => m.group(1)
              case None    => direct
            }
          case None => direct
        }
      case _ => direct
    }
  }

  def isCStringType(ty: String): Boolean =
    ty.replace(" ", "").matches("""(const|volatile|signed|unsigned)*char(\*|\[.*\]).*""")
  def isCString(n: AstNode): Boolean = isCStringType(staticTypeOf(n))

  /** `009-reduce-remaining-holes-4`: is parameter `paramName` of `m` eligible for
    * `strCursorParams` tracking? Every occurrence of the name in the method body must
    * be accounted for by exactly one of: the sole operand of `<operator>.indirection`
    * (`*z`); the sole operand of `++`/`--` (`z++`, `--z`); the LHS of `z += n`/
    * `z -= n`; a direct operand of `==`/`!=` (`z == 0`, matching the EXISTING,
    * unchanged null-check path -- `z`'s own binding is never touched by this
    * mechanism, so that comparison keeps meaning exactly what it already does); a
    * positional argument to an ORDINARY NAMED call (`getDigits(zDate, ...)`,
    * `parseHhMmSs(zDate, p)`) -- SQLite's own dominant real shape for a walked
    * cursor, confirmed live: the great majority of `const char *` cursor parameters
    * are handed to a sub-parser at least once. `argExpr` (below) renders exactly
    * this last case as `Expr.strFrom z z$off` -- the remaining string from the
    * cursor's own current position -- instead of the full original string, which is
    * why the eligibility check and the ONE call-argument rendering site
    * (`argExpr`/`argExprs`, used for every ordinary named call's arguments and
    * nothing else -- never an operator, `mcall`, `alloc`, or `pointerCall`) must
    * agree EXACTLY on which class of call qualifies: `!mfn.startsWith("<operator>")
    * && mfn != "<unknownFullName>"`, the identical test this file already uses
    * elsewhere to mean "an ordinary named call, not something else with a `Call`
    * node's shape"; or (this session's local-cursor generalization) the sole
    * operand of `<operator>.addition`/`.subtraction` whose OTHER operand is not
    * itself string-typed (`z + n`/`n + z`/`z - n`) -- `callExpr`'s and
    * `cursorBaseAndOffset`'s own matching translation case, which this bucket must
    * count EXACTLY the same shapes as, or eligibility and translation drift apart
    * (moved below `isCString`'s own definition, above, specifically so this bucket
    * could call it directly rather than duplicating its logic).
    *
    * Any OTHER occurrence -- a plain `=` target/source, a field/index receiver, an
    * `&z`, an argument to anything OTHER than an ordinary named call -- means at
    * least one reference is unaccounted for, and the counts below will not match,
    * correctly disqualifying the whole parameter.
    *
    * Counting occurrences (rather than walking the AST once and classifying each by
    * its OWN parent) is deliberate: each bucket below counts the SPECIFIC identifier
    * node it wraps (an `<operator>.indirection`/incrOp/augmented-assign/comparison/
    * call-argument position has exactly one or two direct children per call node,
    * each checked individually), so two DIFFERENT occurrences of `z` can never be
    * double-counted into looking like one fully-accounted-for reference.
    *
    * `allowDefiningAssign`: local-variable generalization -- a LOCAL cursor
    * candidate additionally needs its OWN single defining `=` (never `+=`/`-=`,
    * which is `advances`' own bucket already) counted as one more accounted-for
    * occurrence, exactly once. A plain parameter never passes `true` here (its
    * `paramCursors` call site below never does), so this changes nothing about the
    * existing parameter behavior: `defAssigns` is always `0` there, identical to
    * the formula before this parameter existed. The RHS SHAPE of that one
    * assignment is deliberately NOT checked here -- that is `cursorBaseAndOffset`'s
    * job, at the population call site below, which is why that site filters
    * candidates a second time after this one returns `true`. */
  def strCursorEligible(m: Method, paramName: String, allowDefiningAssign: Boolean = false): Boolean = {
    val allRefs = m.body.ast.isIdentifier.name(paramName).l
    if (allRefs.isEmpty) false
    else {
      // `009-reduce-remaining-holes-4`: sees through any number of wrapping
      // `<operator>.cast` layers -- `*(u8*)z`, SQLite's own recurring defensive-
      // cast-before-dereference idiom -- so ONE such site does not disqualify the
      // whole parameter over an occurrence `reads` would otherwise miss entirely.
      // Inlined here (not shared with `rawNameThroughCast`, its counterpart on the
      // read-translation side) because this script's forward-reference rule
      // (`isNullLiteral`'s own doc comment has the full explanation) puts that def
      // well below this one in the file's top-level body.
      def identNameThroughCast(n: AstNode): Option[String] = n match {
        case i: Identifier => Some(i.name)
        case cst: Call if callName(cst) == "<operator>.cast" && kidsOf(cst).size == 2 =>
          identNameThroughCast(kidsOf(cst)(1))
        case _ => None
      }
      val reads = m.body.ast.isCall.filter(c => callName(c) == "<operator>.indirection").l
        .count(c => kidsOf(c) match { case List(inner) => identNameThroughCast(inner).contains(paramName); case _ => false })
      val incrs = m.body.ast.isCall.filter(c => incrOps.contains(callName(c))).l
        .count(c => kidsOf(c) match { case List(i: Identifier) => i.name == paramName; case _ => false })
      val advances = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignmentPlus" ||
                                                    callName(c) == "<operator>.assignmentMinus").l
        .count(c => kidsOf(c) match { case (i: Identifier) :: _ :: Nil => i.name == paramName; case _ => false })
      val nullChecks = m.body.ast.isCall.filter(c => callName(c) == "<operator>.equals" ||
                                                      callName(c) == "<operator>.notEquals").l
        .count(c => kidsOf(c).exists { case i: Identifier => i.name == paramName; case _ => false })
      // `010-reach-90pct-hole-free` US4: `p < end` / `p <= end` / ... -- the four
      // ORDERING comparisons had no bucket at all (only `==`/`!=`, named
      // `nullChecks` above but in fact counting ANY operand occurrence of those
      // two operators, not merely a literal-null check) -- meaning a cursor used
      // in the single most common byte-cursor idiom, a bounded scan loop
      // (`while (p < end) ...`), was DISQUALIFIED from `strCursorParams`
      // entirely, since this occurrence fit no existing bucket. Counted the same
      // way `nullChecks` counts its own two operators, so translation
      // (`expr`'s new same-base-cursor-comparison case) and eligibility agree on
      // exactly which occurrences are accounted for. */
      val orderComparisons = m.body.ast.isCall.filter(c => callName(c) == "<operator>.lessThan" ||
                                                            callName(c) == "<operator>.lessEqualsThan" ||
                                                            callName(c) == "<operator>.greaterThan" ||
                                                            callName(c) == "<operator>.greaterEqualsThan").l
        .count(c => kidsOf(c).exists { case i: Identifier => i.name == paramName; case _ => false })
      val callArgs = m.body.ast.isCall.filter(c => !callName(c).startsWith("<operator>") &&
                                                    callName(c) != "<unknownFullName>").l
        .map(c => kidsOf(c).count { k => aidx(k) >= 1 && (k match {
          case i: Identifier => i.name == paramName; case _ => false }) })
        .sum
      // `009-reduce-remaining-holes-4`: `z[i]` -- C's own `*(z+i)`, read relative
      // to `z`'s CURRENT offset (`expr()`'s matching `indexOps` case does exactly
      // this). Only the RECEIVER position counts here; the index expression itself
      // is translated normally and is not expected to name `paramName` again.
      val indexReads = m.body.ast.isCall.filter(c => indexOps.contains(callName(c))).l
        .count(c => kidsOf(c) match {
          case List(base, _) => base match { case i: Identifier => i.name == paramName; case _ => false }
          case _ => false
        })
      val defAssigns =
        if (!allowDefiningAssign) 0
        else m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
          .count(c => kidsOf(c) match { case (i: Identifier) :: _ :: Nil => i.name == paramName; case _ => false })
      // `009-reduce-remaining-holes-4`: `z + n`/`n + z`/`z - n` -- see the doc
      // comment above for why this must match `callExpr`'s/`cursorBaseAndOffset`'s
      // own translation case exactly, operand-for-operand.
      val arithOperands = m.body.ast.isCall.filter(c => callName(c) == "<operator>.addition" ||
                                                          callName(c) == "<operator>.subtraction").l
        .count(c => kidsOf(c) match {
          case List(a, b) =>
            val leftIsParam = a match { case i: Identifier => i.name == paramName; case _ => false }
            val rightIsParam = b match { case i: Identifier => i.name == paramName; case _ => false }
            (leftIsParam && !isCString(b)) ||
            (callName(c) == "<operator>.addition" && rightIsParam && !isCString(a))
          case _ => false
        })
      // `010-reach-90pct-hole-free`: `z1 - z2`, the OTHER operand ALSO
      // char*-shaped -- the complementary case to `arithOperands`'s own
      // "z +/- n" bucket just above, which deliberately EXCLUDES this shape
      // (`!isCString(b)`) because that bucket's own translation
      // (`cursorBaseAndOffset`/`Expr.strFrom`) produces a NEW POINTER, wrong
      // for a "how far apart are these two buffers" byte-offset computation.
      // `z1 - z2` already has its OWN correct, already-shipped translation --
      // `expr`'s same-base `cStringUnsafe` case a few hundred lines below
      // (subtraction is one of that map's own operators), which reduces to
      // `z1$off - z2$off`, an ordinary integer, exactly like the existing
      // same-base ORDER comparison case already does for `<`/`<=`/`>`/`>=`.
      // Confirmed live to matter: SQLite's own extremely common "how many
      // bytes have I consumed" idiom (`btreeParseCellPtr`'s own `pIter -
      // pCell`, `pCell`/`pIter` both `u8*` into the SAME page buffer) was
      // disqualifying `pIter` from `strCursorParams` ENTIRELY over this one
      // unaccounted occurrence, even though every OTHER occurrence
      // (`*pIter`, `pIter[8]`, `++pIter`, `pIter < pEnd`) already had a
      // bucket. `strCursorBase`'s own same-base check AT THE TRANSLATION
      // SITE (unchanged) is the real guard against subtracting two UNRELATED
      // cursors -- this bucket, like `orderComparisons` above, only needs to
      // acknowledge the occurrence exists.
      val cursorMinusCursor = m.body.ast.isCall.filter(c => callName(c) == "<operator>.subtraction").l
        .count(c => kidsOf(c) match {
          case List(a, b) =>
            val leftIsParam = a match { case i: Identifier => i.name == paramName; case _ => false }
            val rightIsParam = b match { case i: Identifier => i.name == paramName; case _ => false }
            (leftIsParam && isCString(b)) || (rightIsParam && isCString(a))
          case _ => false
        })
      // `010-reach-90pct-hole-free` US4: `zStart = zNum;` -- a cursor's CURRENT
      // value copied (by plain assignment) into some OTHER, non-cursor variable.
      // Not `defAssigns` (that bucket is `paramName` on the LEFT of its OWN
      // single defining assignment); this is `paramName` on the RIGHT of a
      // DIFFERENT variable's assignment -- a bare value read, translated
      // identically to `callArgs`' own "z passed whole to another function" case
      // (`expr`'s `Identifier` dispatch has exactly one rule for a tracked
      // cursor's bare read, `strFrom`, reused for every context that reads one,
      // not just a call argument) -- so eligibility must count it the same way
      // callArgs does, or a function assigning its cursor to a plain local
      // (SQLite's own `zStart = zNum;`, saving a start-of-token position) is
      // wrongly disqualified entirely over an occurrence its own translation
      // already handles soundly.
      //
      // `010-reach-90pct-hole-free`: widened from requiring the LHS to ALSO
      // be a bare identifier to accepting ANY LHS shape (`pInfo->pPayload =
      // pIter;`, confirmed live in `btreeParseCellPtr`) -- `assignTo`'s own
      // translation computes `rhsE = valueOf(rhs)` GENERICALLY, once, at the
      // very top, before ever looking at the LHS's own shape (field, index,
      // bare name, ...), so a tracked cursor's bare-identifier read already
      // translates correctly as the RHS of ANY assignment target, not just
      // another bare local -- the bare-identifier-LHS restriction here was
      // narrower than what the translation itself already supports, for no
      // safety reason specific to the LHS shape. */
      val assignRhsReads = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
        .count(c => kidsOf(c) match {
          case List(lhs, rhs: Identifier) =>
            rhs.name == paramName && (lhs match { case i: Identifier => i.name != paramName; case _ => true })
          case _ => false
        })
      // `010-reach-90pct-hole-free` US4: `orderComparisons`/`incrs`/`advances`
      // all join the "at least one real occurrence" guard too -- a pure scan
      // BOUND like `zEnd` above (`zEnd = zNum + length;`, then only ever
      // compared against, never itself dereferenced or indexed) has `reads ==
      // indexReads == 0` by construction, and so does a "walk until equal"
      // cursor (`while (p != end) p++;`, confirmed live: incremented and
      // equality-compared, never dereferenced or index-read, never
      // order-compared either) -- requiring `reads`/`indexReads` would wrongly
      // disqualify both. `nullChecks` joins too, confirmed live to matter for
      // the BOUND side of exactly this same idiom: `end` in `while (p != end)
      // p++;` is compared ONLY via equality/inequality, never incremented,
      // never order-compared, never dereferenced -- every OTHER bucket is
      // zero, so without this the bound half of the single most common
      // "walk until equal" idiom stays disqualified even once the walking
      // half (`p`) qualifies. The real safety net against a false match was
      // never this guard -- it is `strCursorBase`'s own same-base requirement
      // at the actual comparison site (this file's `expr` dispatch): two
      // unrelated char*s equality-compared, neither derived from the other,
      // simply fail that check and fall through to the existing hole exactly
      // as before, regardless of how permissively either one qualifies here. */
      // `010-reach-90pct-hole-free`: `cursorMinusCursor` joins the "at least
      // one real occurrence" guard too -- a pointer PARAMETER used ONLY as
      // the start marker a walking cursor is later subtracted from
      // (`pCell` in `pIter - pCell`, `pIter` itself never derived from
      // dereferencing/indexing/comparing `pCell` directly) is exactly as
      // real a cursor role as any of the others already here; confirmed
      // live as the reason `pCell` failed this guard even though its own
      // occurrence-accounting was already exhaustive (`assignRhsReads` +
      // `cursorMinusCursor` == `allRefs`, but neither bucket counted as
      // "real" until now).
      // `010-reach-90pct-hole-free`: `*(z++) = hexdigits[...]` (`hexFunc`, live on
      // the real corpus) -- `Val.str` is an IMMUTABLE snapshot of the buffer's
      // bytes at cursor-creation time (`strByte`/`strFrom`, `Semantics.lean`), so
      // no cursor translation can soundly model a STORE through the dereferenced
      // pointer, only reads. Every bucket above counts `z`'s occurrence in
      // `z++` under `incrs` exactly the same whether that increment sits alone
      // or, as here, inside `*(z++) = ...` -- occurrence-accounting has no notion
      // of "this specific occurrence is a write target" at all, so a write-cursor
      // was sailing through eligibility on the SAME bucket a genuine read-only
      // walk uses, then failing later at actual codegen (a brand-new
      // `op:assignment` hole where the plain, un-tracked pointer assignment used
      // to just work) -- a net loss for the one function even though the corpus
      // as a whole still gained. Disqualifies the name OUTRIGHT (not just the one
      // occurrence) the moment it is EVER the base of a dereference that is
      // itself an assignment's LHS, mirroring `identNameThroughCast`'s
      // see-through-casts walk plus `incrOps`' pre/post inc/dec unwrap so
      // `*(u8*)(z++) = ...` and `*(++z) = ...` are caught the same way. */
      def derefWriteBase(n: AstNode): Option[String] = n match {
        case i: Identifier => Some(i.name)
        case c: Call if incrOps.contains(callName(c)) =>
          kidsOf(c) match { case List(i: Identifier) => Some(i.name); case _ => None }
        case c: Call if callName(c) == "<operator>.cast" && kidsOf(c).size == 2 =>
          derefWriteBase(kidsOf(c)(1))
        case _ => None
      }
      val derefWriteTarget = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
        .exists(a => kidsOf(a) match {
          case List(lhs, _) =>
            lhs match {
              case ind: Call if callName(ind) == "<operator>.indirection" =>
                kidsOf(ind) match {
                  case List(inner) => derefWriteBase(inner).contains(paramName)
                  case _ => false
                }
              case _ => false
            }
          case _ => false
        })
      // `010-reach-90pct-hole-free`: `z = zHex = contextMalloc(...);` -- the SAME
      // `hexFunc` site, the OTHER half of it. `derefWriteTarget` above catches `z`
      // (dereferenced-and-written directly), but `zHex` is never itself
      // dereferenced -- it is only ALIASED to `z` through this C chained
      // assignment, which Joern parses as `z = (zHex = contextMalloc(...))`, a
      // nested `<operator>.assignment` Call as `z`'s own RHS, not two sibling
      // statements. `zHex`'s own occurrence-accounting (a `contextMalloc` call
      // makes it a plausible fresh "call-seeded" cursor, base=self, offset=0) has
      // no way to see that `z`, the OUTER assignment's target, gets
      // dereference-written later -- that fact lives entirely in `z`'s own
      // bucket-counting, a different `paramName` this call never runs with.
      // Rather than the much larger job of real alias tracking, disqualifies
      // OUTRIGHT any name that is the LHS of an assignment nested as another
      // assignment's RHS at all: a plain `x = y = expr;` chain always makes `x`
      // and `y` the SAME pointer value, so `y` alone can never be soundly judged
      // a read-only cursor without knowing what happens to `x` too. */
      val isChainedAssignRhs = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
        .exists(outer => kidsOf(outer) match {
          case List(_, rhs: Call) if callName(rhs) == "<operator>.assignment" =>
            kidsOf(rhs) match { case List(innerLhs: Identifier, _) => innerLhs.name == paramName; case _ => false }
          case _ => false
        })
      !derefWriteTarget && !isChainedAssignRhs &&
      (reads + indexReads + orderComparisons + incrs + advances + nullChecks + cursorMinusCursor) > 0 &&
      (reads + incrs + advances + nullChecks + orderComparisons + callArgs + indexReads + defAssigns + arithOperands + assignRhsReads + cursorMinusCursor) == allRefs.size &&
      (!allowDefiningAssign || defAssigns == 1)
    }
  }

  /** A null-literal spelling (`NULL`, `nullptr`, `null`, `None`, `nil`, or a bare `0`) --
    * the same set `expr`'s own literal dispatch recognises and renders as `Val.unit`,
    * plus the integer spelling every one of those macros bottoms out to in C
    * (`#define NULL 0` or `((void*)0)`) but which Joern hands back as its own distinct
    * `Literal` node when the source itself just writes `0`. Used to let a `char*` null
    * CHECK (`z == NULL`, `z == 0`, `z != 0`) through `callExpr`'s `cStringUnsafe` guard
    * below: it needs no address/pointer-arithmetic semantics at all. `Val.beq`
    * (`Syntax.lean`) has an explicit wildcard `_, _ => false` for any two different `Val`
    * constructors, so `.str _ == .unit` evaluates to `false` (a real string is never
    * null) and `.unit == .unit` to `true` (both null) -- exactly the reasoning already
    * relied on for ordinary (non-string) pointer null checks, which never reach this
    * guard at all since `isCString` only matches `char*`/`char[]`.
    *
    * `== 0`/`!= 0` against a pointer is unambiguous in C -- `0` is a null-pointer
    * constant in that position by the language standard, never an integer value being
    * compared against an address -- so admitting it carries none of the ambiguity a
    * bare non-zero literal or a second `char*` operand would. Live-CPG-sampled on
    * SQLite: 276 of 314 still-holing `char*` `==`/`!=` sites (88%) are exactly this
    * spelling, dwarfing the 38 genuine variable/content comparisons left as honest
    * holes. */
  /** `0`, `00`, `0x0`, with an optional sign and the usual `u`/`l` integer suffixes
    * stripped -- every C spelling of the integer zero a pointer gets compared against.
    * A self-contained check rather than a call to `parseIntLiteral`: that def sits far
    * enough below this one in the file's top-level body that Scala's script-style
    * forward-reference rule (a `def` may not reach past an intervening top-level `val`
    * to one declared later) rejects the call outright. */
  def isZeroLiteral(raw: String): Boolean = {
    var t = raw.trim
    if (t.startsWith("-") || t.startsWith("+")) t = t.drop(1)
    t = t.reverse.dropWhile(ch => ch == 'u' || ch == 'U' || ch == 'l' || ch == 'L').reverse
    t == "0" || t.matches("0[xX]0+") || (t.nonEmpty && t.forall(_ == '0'))
  }

  def isNullLiteral(n: AstNode): Boolean = n match {
    case l: Literal =>
      val c = l.code.trim
      c == "None" || c == "null" || c == "nil" || c == "nullptr" || c == "NULL" ||
      isZeroLiteral(c)
    case _ => false
  }

  // ---- C and C++ types ------------------------------------------------------
  //
  // Everything below is about telling apart three things that C spells with much the same
  // syntax: a **number**, a **pointer**, and an **object**. Core models the first and the
  // third; it has no model of an address at all. So each pointer-shaped construct is
  // routed by what its operand's static type says, and the ones that land on "address"
  // keep a hole whose label says *which* address shape it was.

  /** Strip cv-qualifiers and whitespace, so `const unsigned char *` compares equal to
    * `unsigned char*`.
    *
    * `009-reduce-remaining-holes-4`: a trailing `.stripPrefix("static")`, for a
    * DIFFERENT reason than the qualifier strips above -- confirmed live, Joern's
    * own synthesized static type for a `static`-qualified local AGGREGATE
    * declaration (`static struct unix_syscall {...} aSyscall[]` in `os_unix.c`,
    * `static struct {...} aCmd[]` in `test2.c`) glues the storage-class keyword
    * directly onto the struct name with NO separator at all --
    * `"staticunix_syscall"`, not `"static unix_syscall"` -- so this was never a
    * question of stripping " static " like the other qualifiers above; there is
    * no space to find. Every lookup keyed by this string (`structTypeDeclOf`,
    * `typeDeclsByName`, ...) failed outright as a result, taking the WHOLE
    * aggregate's layout down with it (`op:sizeOf:opaque-type`) for a struct
    * Joern's own CPG otherwise reports perfectly normally. Placed at the very
    * end of the chain so it runs whether the original spelling had a space
    * (`"static unix_syscall"`, collapsed to `"staticunix_syscall"` by the
    * preceding `.replace(" ", "")` anyway) or never had one to begin with. */
  def bareType(ty: String): String =
    ty.replace("const ", "").replace("volatile ", "")
      .replace("struct ", "").replace("union ", "").replace("enum ", "")
      .replace(" ", "")
      .stripPrefix("static")

  /** A pointer or an array — a value Core cannot represent, because it is an address.
    * `char[311]` is one of these: an array decays to a pointer. */
  def isPointerType(ty: String): Boolean = {
    val b = bareType(ty)
    // Go spells a pointer type with the star FIRST -- spec "Pointer types": `PointerType =
    // "*" BaseType` -- so `*main.T`/`*int` are pointers; C/C++/Java spell it last. Without
    // this every Go pointer read as `opaque-type` and none of the interior-pointer rules
    // below (`addrKind`, `pointerStructFieldOperand`, `castTargetIsPointer`) could fire on
    // a Go file. Written against `currentFile` (a var declared above) rather than `goFile`
    // (a def declared far below): a script `def` may not forward-reference a later `def`
    // across a `val`.
    val go = currentFile.toLowerCase.endsWith(".go")
    b.endsWith("*") || (go && b.startsWith("*")) || b.matches(""".*\[.*\]""") || b == "std.nullptr_t"
  }

  /** The widths in force, empty when the model is unknown. */
  val modelInts: Map[String, String] =
    dataModelTable.getOrElse(dataModel.toLowerCase, Map.empty)

  /** The typedef graph, taken from the CPG rather than from a table of names we happen to
    * recognise.
    *
    * V8 does almost no arithmetic on the spelling of a fixed-width type. It writes
    * `Address`, `word_t`, `Chunk`, `unsigned_type` — names introduced by `using` /
    * `typedef` inside a class or namespace — and the frontend records each one as a
    * TypeDecl carrying `aliasTypeFullName`, the type it was declared equal to. Following
    * that edge is the difference between *knowing* a width and guessing one: an alias
    * chain that ends at `uint32_t` is a proof that the C++ compiler will truncate to 32
    * bits, and a chain that ends anywhere else (a template parameter, a Windows type with
    * no declaration in this translation unit, a function-pointer type) ends the search
    * with no answer, which is what a hole is for. */
  lazy val typeAliases: Map[String, String] = {
    val ds = cpg.typeDecl.l.filter(_.aliasTypeFullName.nonEmpty)
    val byFull = ds.map(td => bareType(td.fullName) -> bareType(td.aliasTypeFullName.get)).toMap
    // A cast writes the *qualified* name it can see, and that is usually the TypeDecl's
    // `fullName`, so the qualified map is the primary one. The unqualified name is used
    // only when every declaration of that name in the program agrees on the target —
    // `Address` is `uintptr_t` in nine different V8 classes — because a short name that
    // means two things is exactly the case where guessing changes arithmetic.
    val byShort = ds.groupBy(td => bareType(td.name)).collect {
      case (n, tds) if tds.map(td => bareType(td.aliasTypeFullName.get)).distinct.size == 1 =>
        n -> bareType(tds.head.aliasTypeFullName.get)
    }
    val merged = byShort ++ byFull

    // `009-reduce-remaining-holes-4` US4: Joern's OWN alias-field resolution is
    // `ANY` for some simple typedef chains even though the RHS itself is
    // perfectly resolvable elsewhere in this SAME table -- confirmed live:
    // `typedef u32 Pgno;`, where `u32` ALREADY correctly resolves to `"unsigned
    // int"` via ITS OWN typedef entry, yet `Pgno`'s own `aliasTypeFullName` is
    // `ANY` regardless. This is a Joern-internal inconsistency (`typedef u16
    // ht_slot;`, one line away in the SAME header, resolves fine), NOT the
    // missing-header gap `sqlite3.h` generation fixed earlier this session --
    // confirmed by the fact this persists even with `sqlite3.h` present.
    // Text-parses the TypeDecl's own `.code` for the same simple
    // `typedef RHS NAME;` shape (the SAME technique `anonymousNestedAggregate-
    // Members` already uses for a different Joern gap) as a FALLBACK, used
    // ONLY to replace an `ANY` entry, NEVER to override an alias the field
    // already resolved -- that field can correctly expand a macro RHS (like
    // `UINT32_TYPE`) this simple textual parse cannot, so a resolved field
    // value always wins. Conservative in the same shape as every other
    // text-parser in this file: a multi-declarator, array, or function-pointer
    // RHS (`,`/`[`/`(` anywhere in it) does not match at all, and a short name
    // whose declarations disagree stays unresolved -- never guessed. */
    val fromCode: Map[String, String] = {
      val pat = """^\s*typedef\s+([^,;\[\]()]+?)\s+([A-Za-z_]\w*)\s*;\s*$""".r
      cpg.typeDecl.l.flatMap { td =>
        td.code.trim match {
          case pat(rhs, nm) if bareType(nm) == bareType(td.name) =>
            Some(bareType(td.name) -> bareType(rhs))
          case _ => None
        }
      }.groupBy(_._1).collect { case (n, vs) if vs.map(_._2).distinct.size == 1 => n -> vs.head._2 }
    }
    merged.map { case (k, v) => k -> (if (v == "ANY") fromCode.getOrElse(k, v) else v) } ++
      fromCode.filterNot(kv => merged.contains(kv._1))
  }

  /** The fixed-width tag for `ty`, following typedefs, or `None`.
    *
    * The loop is bounded by a visited set because the alias table really does contain
    * self-edges (Joern records the macro `__BEGIN_DECLS` as an alias of itself), and a
    * pointer or function type ends the search rather than being followed, so that
    * `DiscardVirtualMemoryFunction = DWORD(*)(PVOID, SIZE_T)` stays an address and not a
    * `u32`. There is deliberately no default: an unresolved name yields `None` and the
    * caller keeps a hole. */
  def resolveIntType(ty0: String): Option[String] = {
    // `010-reach-90pct-hole-free`: an ENUM type (`(enum DB_enum)choice`,
    // SQLite's own recurring "cast an int to an enum for a switch statement"
    // idiom -- `tclsqlite.c`'s own `DB_enum`/`TTYPE_enum`, `test_malloc.c`'s
    // own `MB_enum`, `test_osinst.c`'s own `VL_enum`) is unconditionally
    // `int`-sized (`i32`) in C, absent an explicit underlying-type extension
    // this project does not otherwise model -- unlike the genuinely
    // data-model-dependent types this function is deliberately cautious
    // about (`long`/`size_t`/...), an enum's width is a language guarantee,
    // not a per-target fact, so hardcoding it here carries none of the
    // "guessing silently" risk this function's own doc comment warns against.
    // Checked on the RAW (const/volatile-stripped but NOT `bareType`'s own
    // enum-KEYWORD-stripped) text, since the keyword itself -- not the tag
    // name alone -- is the only reliable signal Joern's own type tables never
    // separately flag. Neither `isClassType` (no `"enum"` case in its own
    // keyword check) nor the `scalarTypedefs`/`nonClassScalars` fixed sets
    // (a NAME table, not a general "is this an enum" structural test) could
    // ever have caught this on their own.
    if (ty0.replace("const ", "").replace("volatile ", "").trim.startsWith("enum")) Some("i32")
    else {
    var t    = bareType(ty0)
    var seen = Set.empty[String]
    var res  = Option.empty[String]
    var go   = true
    while (go) {
      if (intTypeNames.contains(t)) { res = intTypeNames.get(t); go = false }
      else if (modelInts.contains(t)) { res = modelInts.get(t); go = false }
      else if (seen.contains(t) || isPointerType(t) || t.contains("(")) go = false
      else {
        seen += t
        typeAliases.get(t) match {
          case Some(n) => t = n
          // The chain ends at a name the CPG never defines: a declarative stub may answer.
          case None    => res = stubInt(t); go = false
        }
      }
    }
    res
    }
  }

  /** `005-sizeof-constant-folding`: byte count of a SCALAR type under the resolved
    * data model -- `resolveIntType`'s width label (`"i32"`/`"u64"`/...) divided by
    * 8, reused exactly as `<operator>.cast` already computes it, plus one
    * `sizeof`-specific addition `resolveIntType` deliberately does not cover: bare
    * `char`/`signed char`/`unsigned char` is unconditionally 1 byte, guaranteed by
    * the C standard itself regardless of data model -- unlike `resolveIntType`'s
    * OTHER exclusion of bare `char` (correct and load-bearing there: char's
    * *signedness* is implementation-defined, which matters for a cast's wrapping
    * behaviour and does not matter for a byte count). Deliberately NOT added to
    * the shared `intTypeNames` table -- that would silently change
    * `<operator>.cast`'s own, unrelated, already-correct behaviour for an
    * unrequested reason. `None` for anything this cannot resolve (an aggregate, an
    * opaque type, or a data-model-dependent type under an unspecified model). */
  /** `009-reduce-remaining-holes-4`: `float`/`double` join the literal-1-byte
    * `char` family as the OTHER scalar widths that are not data-model
    * dependent -- unlike `int`/`long`/a pointer (LP64 vs ILP32 vs LLP64,
    * `dataModelTable`'s own reason for existing), IEEE-754 single/double
    * precision is 4/8 bytes on every target this project's `dataModel`
    * parameter distinguishes, so hardcoding them here carries none of the
    * "guessing a width silently" risk `resolveIntType`'s own doc comment
    * warns against for the genuinely model-dependent types. Missing until
    * now: confirmed live, `sqlite3_value`'s own `union MemValue { double r;
    * ... }` -- the ONE anonymous union `aggregateSizeofBytes` was built and
    * "verified" against earlier this session -- never actually resolved,
    * because `scalarSizeofBytes("double")` fell through to `resolveIntType`,
    * which naturally does not recognise a floating-point spelling at all. */
  def scalarSizeofBytes(ty: String): Option[Int] = bareType(ty) match {
    case "char" | "signedchar" | "unsignedchar" => Some(1)
    case "float"                                => Some(4)
    case "double"                                => Some(8)
    case t                                       => resolveIntType(t).map(w => w.drop(1).toInt / 8)
  }

  /** `005-sizeof-constant-folding`: a pointer's `sizeof` is not a per-type fact at
    * all -- it is definitionally the target data model's own pointer width, the
    * same three `dataModel` values `dataModelTable` is already keyed by (LP64/
    * LLP64 = Pointers are 64-bit; ILP32 = Pointers are 32-bit). `None` for an
    * unspecified/unlisted model, mirroring `resolveIntType`'s own "guessing a
    * width silently is exactly the defect this exists to prevent" rule. */
  def pointerSizeofBytes: Option[Int] = dataModel.toLowerCase match {
    case "lp64" | "llp64" => Some(8)
    case "ilp32"          => Some(4)
    case _                => None
  }

  /** `005-sizeof-constant-folding`: `<element>[<N>]`, matching the OUTERMOST
    * dimension of a (possibly multi-dimensional) array's `typeFullName`.
    * `sizeofBytes` below recurses on `<element>`, which naturally unwinds a
    * multi-dimensional shape one dimension per call -- confirmed directly against
    * a live CPG, not assumed: `int arr[4][8]` is `typeFullName = "int[4][8]"`
    * (nested bracket suffixes, outermost last), so `sizeofBytes` on it correctly
    * computes `4 (int) * 4 * 8 = 128`. Research.md's own Phase 0 pass originally
    * scoped this to one dimension only because the multi-dimensional shape had not
    * yet been checked against a live CPG at spec-writing time; verified during
    * implementation and folded in here rather than left an unmeasured guess, per
    * this project's own "measure, don't assume" standard applied to a scope
    * decision made mid-implementation, not just at planning time. */
  val arrayShape = """^(.+)\[(\d+)\]$""".r

  /** `008-reduce-remaining-holes-3` US1's own broader counterpart to `arrayShape`
    * above -- ANY bracket contents, not just a literal integer, so a macro-sized
    * declarator (`MemPage *apOld[NB];`) can be recognized as array-SHAPED at all
    * before `resolveMacroArraySize` (below) tries to resolve `NB` itself.
    * Promoted to a top-level `lazy val` (was local to `boxedArrays`'s own
    * per-method block) so `009-reduce-remaining-holes-4`'s
    * `closedIrefOutParam`/`closedIrefOutParamsTransitive` can reuse it too --
    * confirmed live this session that they needed exactly the same macro-size
    * fallback `boxedArrays` already has and `arrayShape` alone does not. */
  lazy val arrayShapeAny = """^(.+)\[(.+)\]$""".r

  /** `008-reduce-remaining-holes-3` US1: a local array's declared size, when
    * Joern's own type string does NOT carry a literal integer (`arrayShape`
    * above requires `\d+`) but a raw, unresolved size EXPRESSION instead --
    * Joern preserves the source text verbatim inside the brackets since it never
    * runs the preprocessor.
    *
    * Confirmed live against this corpus before writing this, not assumed: the
    * common real shape is NOT a bare macro name alone, but `MACRO +/- INTEGER`
    * arithmetic (`u8[NB+2]`, `char[MAX_PATHNAME+1]`, `char[SQLITE_MAX_PATHLEN+2]`
    * -- a defensive "reserve a few extra bytes" pattern) -- a first version of
    * this fix that only matched a bare macro name would have resolved close to
    * none of the 20 non-digit-bracket locals sampled live on this corpus. A
    * `sizeof(...)`-based size expression (`u8[sizeof(aJournalMagic)+4]`,
    * `u32[((int)(sizeof(aTable)/sizeof(aTable[0])))]`, also seen in that same
    * live sample) is explicitly NOT resolved here -- it needs a different
    * mechanism entirely and stays an honest hole; `macroSizeExpr` below simply
    * does not match that shape, so it falls through unchanged.
    *
    * Deliberately narrow and separate from `arrayShape`: this regex/helper pair
    * is used ONLY by `boxedArrays`'s own construction below, never touching
    * `arrayShape` itself or its other four call sites (`sizeofBytes`,
    * `memberSizeofBytes`, `closedIrefOutParam`'s array check) -- widening a
    * shared helper's behavior for one caller's new need is exactly the kind of
    * change that risks an unrelated silent regression elsewhere, so this stays
    * its own, narrowly-scoped mechanism instead. */
  val macroSizeExpr = """^([A-Za-z_]\w*)\s*([+-]\s*\d+)?$""".r

  /** A single `#define NAME <integer literal>` line -- one identifier, one
    * decimal integer, nothing else. Deliberately excludes function-like macros
    * (`#define F(x) ...`), multi-token expressions, and anything not a bare
    * integer -- those stay unresolved, matching FR-002's "never guess"
    * discipline. */
  // Confirmed live against this corpus, not assumed at design time: a trailing
  // `/* ... */` documentation comment on the SAME line as the value is the
  // common real shape (`#define NB 3  /* (NN*2+1): Total pages... */` in
  // btree.c) -- a first version of this regex without the optional trailing
  // comment matched zero real `#define` lines in this corpus at all, only
  // caught by adding a temporary diagnostic print and checking the ACTUAL source
  // line rather than assuming the "nothing else on the line" shape from
  // spec.md's own FR-002 wording meant literally nothing, comments included.
  val defineLine = """^\s*#\s*define\s+([A-Za-z_]\w*)\s+(\d+)\s*(?:/\*.*\*/\s*)?$""".r

  /** Per-file `#define` table, built once per declaring file and cached (the
    * same file's own macros are checked for every candidate array declared in
    * it). A name defined more than once in the same file with different values
    * is dropped from the table entirely -- ambiguous, not guessed, the same
    * "every declaration agrees, or it is not trusted" discipline `typeAliases`
    * and `globalTypes` already use elsewhere in this file. A macro defined in a
    * DIFFERENT file (a shared header) is intentionally invisible here: reading
    * only the declaring file's own text, not following `#include`, is what
    * keeps this a bounded, single-file text scan rather than a second
    * preprocessor. */
  // `Method.filename` is relative to the ORIGINAL `joern-parse` input root, not
  // to this script's own working directory -- confirmed live: `m.filename` for a
  // `btree.c` method is the bare string `"btree.c"`, which does not exist relative
  // to `cartographer/`'s own cwd. `cpg.metaData.root` recovers the root path
  // Joern itself recorded at parse time (confirmed live: joining it with a bare
  // filename resolves to a real, readable file), so every lookup below joins
  // through it rather than trusting a bare filename to already be openable.
  lazy val sourceRoot: Option[String] = cpg.metaData.root.headOption
  val fileDefinesCache = scala.collection.mutable.Map.empty[String, Map[String, Int]]
  def fileDefines(relPath: String): Map[String, Int] = fileDefinesCache.getOrElseUpdate(relPath, {
    try {
      val f = new java.io.File(relPath)
      val resolved = if (f.isAbsolute) f else sourceRoot.map(r => new java.io.File(r, relPath)).getOrElse(f)
      val found = scala.io.Source.fromFile(resolved).getLines()
        .flatMap(defineLine.findFirstMatchIn).map(m => m.group(1) -> m.group(2).toInt).toList
      found.groupBy(_._1).collect { case (nm, vs) if vs.map(_._2).distinct.size == 1 => nm -> vs.head._2 }
    } catch { case _: Exception => Map.empty }
  })

  /** `009-reduce-remaining-holes-4` US4: whole-file text, cached per file --
    * `anonymousNestedAggregateMemberSizes` needs REAL, untruncated source text
    * for a large struct declaration; `TypeDecl.code` is silently capped by
    * Joern itself (confirmed live: exactly 1000 characters for `sqlite3_value`'s
    * own declaration, cutting its closing brace off mid-comment). Reuses the
    * SAME `sourceRoot`-relative file-resolution `fileDefines` already
    * established, not a new path-handling scheme. */
  val fileLinesCache = scala.collection.mutable.Map.empty[String, List[String]]
  def fileLines(relPath: String): List[String] = fileLinesCache.getOrElseUpdate(relPath, {
    try {
      val f = new java.io.File(relPath)
      val resolved = if (f.isAbsolute) f else sourceRoot.map(r => new java.io.File(r, relPath)).getOrElse(f)
      scala.io.Source.fromFile(resolved).getLines().toList
    } catch { case _: Exception => Nil }
  })

  // ------------------------------------------------------------ C++ named constants
  /** C++ only. A named integer constant -- a `static const`/`static constexpr` data
    * member with an in-class initializer, or a `const`/`constexpr` variable at namespace
    * scope -- has a value fixed at compile time, but c2cpg gives the translated body no
    * binding to read it from: a member is a TYPE_DECL MEMBER, a namespace variable a
    * LOCAL of a `<global>` method whose namespace body the exporter does not translate.
    * Every read was an unbound name (`Double::kSignificandSize` became
    * `field:kSignificandSize:non-object`, a bare `kDenormalExponent` an unbound operand)
    * and holed at runtime. Such a read is replaced by the constant's value, evaluated
    * from its single-line declaration under C++'s integer rules (literal types, integral
    * promotion, the usual arithmetic conversions, unsigned wrap-around). Anything this
    * cannot evaluate exactly -- a macro, a multi-line or non-integer declaration, a
    * member that is not both static and const, a signed overflow, a shift out of range,
    * more than one candidate declaration -- is left exactly as it was. C files never
    * reach this (`cxxFileName`); C file-scope globals keep their `setGlobal` model. */
  /** A corpus is C++ when it has no C translation unit and either a C++ source or
    * header, or -- a header-only library -- a `.h` with a C++-only declaration
    * (`namespace n {`, `template <`, `class C {`/`:`). `native_c.cpp_corpus` is the
    * same rule for the native oracle. Only in a C++ corpus is a `.h` read as C++. */
  lazy val cxxCorpus: Boolean = {
    val names = cpg.file.name.l
    val lower = names.map(_.toLowerCase)
    val token = """^\s*(?:namespace\s+\w+\s*\{|template\s*<|class\s+\w+\s*(?:final\s*)?[:{])""".r
    if (lower.exists(_.endsWith(".c"))) false
    else if (lower.exists(n => List(".cc", ".cpp", ".cxx", ".hh", ".hpp", ".hxx").exists(e => n.endsWith(e)))) true
    else names.filter(_.toLowerCase.endsWith(".h")).exists(f => fileLines(f).exists(l => token.findFirstIn(l).isDefined))
  }
  def cxxFileName(f: String): Boolean = {
    val l = f.toLowerCase
    List(".cc", ".cpp", ".cxx", ".hh", ".hpp", ".hxx").exists(e => l.endsWith(e)) || (l.endsWith(".h") && cxxCorpus)
  }
  lazy val cxxTypeDecls: Map[String, TypeDecl] =
    cpg.typeDecl.isExternal(false).l.filter(t => cxxFileName(t.filename)).map(t => t.fullName -> t).toMap
  lazy val cxxGlobalLocals: Map[String, List[(Local, String)]] =
    cpg.method.nameExact("<global>").l.filter(m => cxxFileName(m.filename))
      .flatMap(m => m.local.l.map(l => (l, m.filename))).groupBy(_._1.name)

  final case class CxxConst(v: BigInt, t: String)

  /** `(type tag, initializer text)` of `name`'s declaration on `line` of `file`: the
    * specifiers must include `const` or `constexpr` (and `static`, for a member), and
    * the rest must be one integer type. */
  def cxxDeclaration(file: String, line: Option[Int], name: String, member: Boolean): Option[(String, String)] = {
    val text = line.flatMap(n => fileLines(file).lift(n - 1)).getOrElse("")
    val re = ("""(?:^|[;{}])\s*([A-Za-z_][\w\s]*?)\s*\b""" + java.util.regex.Pattern.quote(name) +
              """\s*=\s*([^;{}]+);""").r
    re.findFirstMatchIn(text).flatMap { mt =>
      val words = mt.group(1).trim.split("\\s+").toList
      val ty = words.filterNot(Set("static", "const", "constexpr", "inline").contains).mkString(" ")
      val const = words.contains("const") || words.contains("constexpr")
      if (!const || (member && !words.contains("static")) || ty.isEmpty ||
          words.exists(w => w == "volatile" || w == "mutable" || w == "extern")) None
      else resolveIntType(ty).map(tag => (tag, mt.group(2).trim))
    }
  }

  def cxxBits(t: String): Int = t.drop(1).toInt
  def cxxFits(v: BigInt, t: String): Boolean =
    if (t.startsWith("i")) v >= -(BigInt(1) << (cxxBits(t) - 1)) && v < (BigInt(1) << (cxxBits(t) - 1))
    else v >= 0 && v < (BigInt(1) << cxxBits(t))
  /** An integral conversion: modular into an unsigned type; refused when a signed
    * target cannot hold the value (implementation-defined before C++20). */
  def cxxConvert(v: BigInt, t: String): Option[CxxConst] =
    if (cxxFits(v, t)) Some(CxxConst(v, t))
    else if (t.startsWith("u")) Some(CxxConst(v.mod(BigInt(1) << cxxBits(t)), t))
    else None
  /** An arithmetic result in type `t`: wraps if unsigned; a signed overflow is UB. */
  def cxxResult(v: BigInt, t: String): Option[CxxConst] =
    if (t.startsWith("u")) cxxConvert(v, t) else Some(CxxConst(v, t)).filter(c => cxxFits(c.v, t))

  /** Evaluate an integer constant expression; `lookup` resolves its identifiers. */
  def cxxEval(src: String, lookup: String => Option[CxxConst]): Option[CxxConst] = {
    val tok = """\s*(0[xXbB][0-9a-fA-F']+[uUlL]*|\d[\d']*[uUlL]*|[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*|<<|>>|[-+*/%&|^~()])""".r
    val toks = scala.collection.mutable.ArrayBuffer.empty[String]
    var rest = src
    while (rest.trim.nonEmpty) {
      tok.findPrefixMatchOf(rest) match {
        case Some(m) => toks += m.group(1).replaceAll("\\s+", ""); rest = rest.substring(m.end)
        case None    => return None
      }
    }
    var pos = 0
    def peek = if (pos < toks.size) toks(pos) else ""
    val levels = List(Set("|"), Set("^"), Set("&"), Set("<<", ">>"), Set("+", "-"), Set("*", "/", "%"))
    def unary(): Option[CxxConst] = peek match {
      case "-" | "+" | "~" =>
        val op = toks(pos); pos += 1
        unary().flatMap { a =>
          val t = promoteInt(a.t)
          op match {
            case "+" => Some(CxxConst(a.v, t))
            case "-" => cxxResult(-a.v, t)
            case _   => cxxResult(if (t.startsWith("u")) (BigInt(1) << cxxBits(t)) - 1 - a.v else -a.v - 1, t)
          }
        }
      case "(" =>
        pos += 1
        val v = level(0)
        if (peek == ")") { pos += 1; v } else None
      case t if t.nonEmpty && t.head.isDigit =>
        pos += 1
        for (v <- parseIntLiteral(t); ty <- cIntegerLiteralType(t)) yield CxxConst(v, ty)
      case t if t.nonEmpty && (t.head.isLetter || t.head == '_') => pos += 1; lookup(t)
      case _ => None
    }
    def level(i: Int): Option[CxxConst] =
      if (i == levels.size) unary()
      else {
        var acc = level(i + 1)
        while (acc.isDefined && levels(i).contains(peek)) {
          val op = toks(pos); pos += 1
          acc = for (a <- acc; b <- level(i + 1); r <- cxxBinary(op, a, b)) yield r
        }
        acc
      }
    val out = level(0)
    if (pos == toks.size) out else None
  }

  def cxxBinary(op: String, a: CxxConst, b: CxxConst): Option[CxxConst] =
    if (op == "<<" || op == ">>") {
      val t = promoteInt(a.t)
      if (b.v < 0 || b.v >= cxxBits(t) || (t.startsWith("i") && a.v < 0)) None
      else if (op == ">>") Some(CxxConst(a.v >> b.v.toInt, t))
      else cxxResult(a.v << b.v.toInt, t)
    } else {
      val t = commonInt(a.t, b.t)
      for (x <- cxxConvert(a.v, t); y <- cxxConvert(b.v, t);
           r <- op match {
             case "+" => cxxResult(x.v + y.v, t)
             case "-" => cxxResult(x.v - y.v, t)
             case "*" => cxxResult(x.v * y.v, t)
             // BigInt `/` and `%` truncate toward zero, as C++ does.
             case "/" => if (y.v == 0) None else cxxResult(x.v / y.v, t)
             case "%" => if (y.v == 0) None else cxxResult(x.v % y.v, t)
             case "&" => cxxResult(x.v & y.v, t)
             case "|" => cxxResult(x.v | y.v, t)
             case "^" => cxxResult(x.v ^ y.v, t)
             case _   => None
           }) yield r
    }

  /** The classes lexically enclosing `fullName`'s scope, innermost first. */
  def cxxClassChain(fullName: String): List[TypeDecl] = {
    val segs = fullName.split(":", 2)(0).split('.').toList
    (segs.length to 1 by -1).toList.flatMap(k => cxxTypeDecls.get(segs.take(k).mkString(".")))
  }

  val cxxConstCache = scala.collection.mutable.Map.empty[(String, String), Option[CxxConst]]
  def cxxCached(key: (String, String))(compute: => Option[CxxConst]): Option[CxxConst] =
    cxxConstCache.get(key) match {
      case Some(v) => v
      case None => val v = compute; cxxConstCache(key) = v; v
    }

  /** `name` read in the scope of `classes` (innermost first): a class that declares a
    * member of that name decides it (a member that is not a constant shadows any
    * namespace constant); otherwise the one namespace-scope constant of that name. */
  def cxxLookup(classes: List[TypeDecl], name: String, depth: Int): Option[CxxConst] =
    if (depth > 16) None
    else if (name.contains("::")) {
      val parts = name.split("::").toList
      cxxNamedClass(parts.init.mkString("."), classes.headOption.map(_.fullName).getOrElse(""))
        .flatMap(td => cxxMemberConst(td, parts.last, depth))
    } else classes.find(_.member.nameExact(name).nonEmpty) match {
      case Some(td) => cxxMemberConst(td, name, depth)
      case None => cxxNamespaceConst(name, depth)
    }

  def cxxMemberConst(td: TypeDecl, name: String, depth: Int): Option[CxxConst] =
    cxxCached((td.fullName, name))(td.member.nameExact(name).l match {
      case List(mem) =>
        cxxDeclaration(td.filename, mem.lineNumber, name, member = true).flatMap { case (tag, init) =>
          cxxEval(init, n => cxxLookup(cxxClassChain(td.fullName), n, depth + 1))
            .flatMap(v => cxxConvert(v.v, tag))
        }
      case _ => None
    })

  def cxxNamespaceConst(name: String, depth: Int): Option[CxxConst] =
    cxxCached(("<namespace>", name))(cxxGlobalLocals.getOrElse(name, Nil) match {
      case List((l, file)) =>
        cxxDeclaration(file, l.lineNumber, name, member = false).flatMap { case (tag, init) =>
          cxxEval(init, n => cxxLookup(Nil, n, depth + 1)).flatMap(v => cxxConvert(v.v, tag))
        }
      case _ => None
    })

  /** The class a qualifier `A` (or `A.B`) names from `fromScope`: the innermost
    * enclosing namespace or class that declares it, as C++ name lookup finds it. */
  def cxxNamedClass(qualifier: String, fromScope: String): Option[TypeDecl] = {
    val segs = fromScope.split(":", 2)(0).split('.').toList.filter(_.nonEmpty)
    (segs.length to 0 by -1).iterator
      .map(k => cxxTypeDecls.get((segs.take(k) :+ qualifier).mkString(".")))
      .collectFirst { case Some(t) => t }
  }

  /** Does `i` name a declared local or parameter? c2cpg also gives every name it could
    * not resolve a LOCAL of its own, whose code is the bare name (`kDenormalExponent`,
    * or `Double` in `Double::kSignificandSize`); a real declaration's code carries its
    * declarator (`const int kSignificandSize`), and a namespace variable's is
    * `<global> name`. */
  def cxxDeclaredLocal(i: Identifier): Boolean = i.refsTo.l.exists {
    // A namespace variable is reached through a `<global> name` LOCAL (closure-bound to
    // the file scope); a lambda's other captured variables are declared locals.
    case l: Local => val code = l.code.trim
      !code.startsWith("<global>") && (l.closureBindingId.nonEmpty || code != l.name)
    case _: MethodParameterIn => true
    case _ => false
  }

  /** The named C++ constant a bare read denotes, if it is one. */
  def cxxConstOf(i: Identifier): Option[CxxConst] = {
    val m = i.method
    if (cFile(m.filename) && !cDeclared(i))
      cEnumConstant(m.filename, i.name).orElse(
        if (!cUndefinedName(i)) None
        else constantFacts.get((m.filename, i.name)).map { case (t, v) => CxxConst(v, t) })
    else if (!cxxFileName(m.filename) || i.name == "this" || cxxDeclaredLocal(i)) None
    else cxxLookup(cxxClassChain(m.fullName), i.name, 0)
  }

  /** A name a C function reads that nothing in the analysed sources defines: not a local,
    * parameter, global or function, and never assigned here. Read as a variable it would
    * silently be `unit`. `NULL` is left alone: `unit` is Core's null pointer. */
  def cUndefinedName(i: Identifier): Boolean =
    cFile(i.method.filename) && i.name != "NULL" && !cDeclared(i) &&
      !globalTypes.contains(i.name) && !globalFacts.contains(i.name) && !methodNames.contains(i.name) &&
      !cAssignedNames(i.method).contains(i.name)

  /** `cxxDeclaredLocal`, except that c2cpg's placeholder for a name it could not resolve
    * (code `<unknown> X`) is not a declaration. */
  def cDeclared(i: Identifier): Boolean = cxxDeclaredLocal(i) && !i.refsTo.l.exists {
    case l: Local => l.code.trim == "<unknown> " + l.name
    case _ => false
  }

  lazy val methodNames: Set[String] = cpg.method.isExternal(false).name.toSet
  val cAssignedCache = scala.collection.mutable.Map.empty[String, Set[String]]
  def cAssignedNames(m: Method): Set[String] = cAssignedCache.getOrElseUpdate(m.fullName,
    m.ast.isCall.filter(c => callName(c).startsWith("<operator>.assignment")).l
      .flatMap(c => kidsOf(c).headOption).collect { case i: Identifier => i.name }.toSet)

  // ---- C file-scope variables ----------------------------------------------------------
  // Core has one globals frame keyed by bare name. A variable is read only if its starting
  // value is known, one file defines the name, and no use lets it change unseen.

  /** A C identifier that means a file-scope variable. */
  def cGlobalRef(i: Identifier): Boolean = globalFacts.nonEmpty && cFile(i.method.filename) &&
    !cDeclared(i) && (globalFacts.contains(i.name) || i.refsTo.l.exists {
      case l: Local => l.code.trim.startsWith("<global>")
      case _ => false
    })

  def cGlobalShape(name: String): Option[ujson.Value] = globalFacts.get(name) match {
    case Some(List((_, v))) if !v.isNull && cGlobalExpr(v).isDefined => Some(v)
    case _ => None
  }

  /** Names used in a way the translation cannot follow: a scalar whose address is taken,
    * an array used other than by indexing, a struct used other than through its fields. */
  lazy val cGlobalEscapes: Set[String] = cpg.identifier.l.filter(cGlobalRef).filterNot { i =>
    globalFacts.get(i.name) match {
      case Some(List((_, v))) if !v.isNull => cUseAllowed(v(0).str, i)
      case _ => false
    }
  }.map(_.name).toSet

  /** Can the translation follow this use of a variable of that shape? */
  def cUseAllowed(shape: String, i: Identifier): Boolean = {
    val (parent, first) = i.astParent match {
      case c: Call => (callName(c), kidsOf(c).headOption.exists(_.id == i.id))
      case _ => ("", false)
    }
    shape match {
      case "array" => first && parent.toLowerCase.endsWith("indexaccess") || parent == "<operator>.sizeOf"
      case "struct" => first && parent.toLowerCase.endsWith("fieldaccess") ||
        parent == "<operator>.addressOf" || parent == "<operator>.sizeOf"
      case _ => parent != "<operator>.addressOf"
    }
  }

  def cGlobalUsable(name: String): Boolean = cGlobalShape(name).isDefined && !cGlobalEscapes.contains(name)

  /** The Core expression building a starting value; None for a function outside the sources. */
  def cGlobalExpr(v: ujson.Value): Option[ujson.Obj] = {
    def box(entries: List[(String, Option[ujson.Obj])]): Option[ujson.Obj] =
      if (entries.exists(_._2.isEmpty)) None
      else Some(ujson.Obj("k" -> "boxFields",
        "fields" -> ujson.Arr.from(entries.map { case (k, e) => ujson.Arr(ujson.Str(k), e.get) })))
    v(0).str match {
      case "int" => Some(ujson.Obj("k" -> "int", "v" -> v(2).str))
      case "null" => Some(ujson.Obj("k" -> "unit"))
      case "str" => Some(ujson.Obj("k" -> "str", "v" -> v(1).str))
      case "fn" => cpg.method.isExternal(false).nameExact(v(1).str).l match {
        case List(f) => Some(fnValue(f.fullName))
        case _ => None
      }
      case "array" => box(v(1).arr.toList.zipWithIndex.map { case (e, n) => n.toString -> cGlobalExpr(e) })
      case "struct" => box(v(1).arr.toList.map(f => f(0).str -> cGlobalExpr(f(1))))
      case _ => None
    }
  }

  // A `static` inside a function keeps its value between calls. Each gets a slot of its own
  // in the globals frame, filled once by its file's setup.

  /** `value`: the slot and starting value; None: reads are refused. */
  final case class CStatic(name: String, value: Option[(String, ujson.Value)], initIds: Set[Long])

  val cStaticCache = scala.collection.mutable.Map.empty[String, List[CStatic]]

  /** The statics of `m` whose translation changes. One that provably never changes and has
    * no usable value is left as it was: re-running its initializer gives the same value. */
  def cStatics(m: Method): List[CStatic] = cStaticCache.getOrElseUpdate(m.fullName + "\t" + m.filename, {
    if (!globalTableLoaded || !cFile(m.filename) || m.name == "<global>") Nil
    else {
      val locals = m.ast.isLocal.l
      val params = m.parameter.name.toSet
      locals.filter(_.code.trim.startsWith("static ")).groupBy(_.name).toList.sortBy(_._1).flatMap {
        case (name, decls) =>
          val uses = m.ast.isIdentifier.l.filter(_.name == name)
          // The declaration's initializer: the first assignment to the name on its line.
          // c2cpg repeats it for a sized array, at the same column.
          val onLine = decls.head.lineNumber.toList.flatMap { line =>
            m.ast.isCall.l.filter(c => callName(c) == "<operator>.assignment" && c.lineNumber.contains(line))
              .filter(c => kidsOf(c).headOption.exists {
                case i: Identifier => i.name == name
                case _ => false
              })
          }
          val column = onLine.flatMap(_.columnNumber.map(_.intValue)).minOption
          val init = onLine.filter(_.columnNumber.map(_.intValue) == column)
          val initIds = init.map(_.id).toSet
          val fact = staticFacts.get((m.filename, m.name, name))
          val ty = decls.head.typeFullName
          val shape = fact.flatMap(f => if (f._2.isNull) None else Some(f._2(0).str)).getOrElse(
            if (ty.contains("[")) "array" else if (isClassType(ty) && !ty.contains("*")) "struct" else "scalar")
          val others = uses.filterNot(i => init.exists(c => kidsOf(c).head.id == i.id))
          // Written: the name, or an element or member of it, is assigned, stepped or addressed.
          val written = others.exists { i =>
            var top: AstNode = i
            var up = top.astParent
            while (up match {
                     case c: Call => (callName(c).toLowerCase.endsWith("indexaccess") ||
                       callName(c).toLowerCase.endsWith("fieldaccess")) && kidsOf(c).headOption.exists(_.id == top.id)
                     case _ => false
                   }) { top = up.asInstanceOf[AstNode]; up = top.astParent }
            up match {
              case c: Call =>
                val op = callName(c);
                (op.startsWith("<operator>.assignment") && kidsOf(c).headOption.exists(_.id == top.id)) ||
                  op.endsWith("Increment") || op.endsWith("Decrement") || op == "<operator>.addressOf"
              case _ => false
            }
          }
          val escaped = !others.forall(cUseAllowed(shape, _))
          val shadowed = params.contains(name) || locals.count(_.name == name) > 1
          val usable = !shadowed && !escaped &&
            fact.exists { case (_, v) => !v.isNull && cGlobalExpr(v).isDefined }
          val unchanging = fact.exists(_._1) || (!written && !escaped) ||
            (decls.head.code.contains("const ") && !decls.head.code.contains("*"))
          if (usable) List(CStatic(name, Some(s"$name@${m.filename}:${m.name}" -> fact.get._2), initIds))
          else if (unchanging && !shadowed) Nil
          else List(CStatic(name, None, initIds))
      }
    }
  })

  lazy val cStaticInits: List[(String, String, ujson.Value)] =
    cpg.method.isExternal(false).l.flatMap(m =>
      cStatics(m).flatMap(_.value).map { case (slot, v) => (m.filename, slot, v) })
      .distinctBy(_._2).sortBy(_._2)

  var cStaticInitIds = Set.empty[Long]

  /** Point every mention of a changed static at its slot, or refuse its reads. */
  def cStaticRewrite(statics: List[CStatic], body: ujson.Obj): ujson.Obj = {
    val by = statics.map(s => s.name -> s).toMap
    // A static stepped as a string cursor also carries a `$off` local: not followed.
    val cursors = statics.map(_.name).filter(n => ujson.write(body).contains("\"" + n + "$off\"")).toSet
    def slot(n: String): Option[String] = by(n).value.map(_._1).filterNot(_ => cursors(n))
    def go(v: ujson.Value): ujson.Value = v match {
      case o: ujson.Obj =>
        val kind = o.value.get("k").map(_.str).getOrElse("")
        if (kind == "name" && by.contains(o("v").str)) {
          val n = o("v").str
          slot(n).map(s => ujson.Obj("k" -> "name", "v" -> s)).getOrElse(hole("static:no-value:" + n))
        } else {
          val out = ujson.Obj.from(o.value.toSeq.map { case (k, x) => k -> go(x) })
          if ((kind == "assign" || kind == "setGlobal") && by.contains(o("x").str)) {
            out("k") = "setGlobal"
            out("x") = slot(o("x").str).getOrElse("refused@" + o("x").str)
          }
          out
        }
      case a: ujson.Arr => ujson.Arr.from(a.value.map(go))
      case other => other
    }
    go(body).asInstanceOf[ujson.Obj]
  }

  /** A C file's setup: each variable it defines gets its starting value. */
  def cGlobalInit(file: String): ujson.Obj = seqOf(
    globalFacts.toList.collect { case (name, List((rel, _))) if rel == file && cGlobalUsable(name) => name }.sorted
      .map(name => ujson.Obj("k" -> "setGlobal", "x" -> name, "e" -> cGlobalExpr(cGlobalShape(name).get).get)) ++
    cStaticInits.collect { case (rel, slot, v) if rel == file =>
      ujson.Obj("k" -> "setGlobal", "x" -> slot, "e" -> cGlobalExpr(v).get) })

  // ---- C enum constants ----------------------------------------------------------------
  // Read as a bare name, an enum constant is unbound at run time: it has to be its value.

  def cFile(f: String): Boolean = f.endsWith(".c") || f.endsWith(".h")

  def isEnumDecl(td: TypeDecl): Boolean = {
    val head = td.code.takeWhile(_ != '{')
    head.matches("(?s).*\\benum\\b.*") && !head.matches("(?s).*\\b(struct|union|class)\\b.*")
  }

  /** The `int` an enumerator's initializer denotes, over literals, earlier constants and
    * integer operators; anything else is unknown. */
  def cEnumEval(n: AstNode, known: String => Option[BigInt]): Option[BigInt] = {
    val v: Option[BigInt] = n match {
      case l: Literal => parseIntLiteral(l.code.trim).map(x => BigInt(x.toString))
      case i: Identifier => known(i.name)
      case c: Call =>
        val kids = kidsOf(c).map(cEnumEval(_, known))
        (callName(c), kids) match {
          case ("<operator>.minus", List(Some(a))) => Some(-a)
          case ("<operator>.plus", List(Some(a))) => Some(a)
          case ("<operator>.not", List(Some(a))) => Some(~a)
          case (op, List(Some(a), Some(b))) => op match {
            case "<operator>.addition" => Some(a + b)
            case "<operator>.subtraction" => Some(a - b)
            case "<operator>.multiplication" => Some(a * b)
            case "<operator>.shiftLeft" if b >= 0 && b < 31 => Some(a << b.toInt)
            case "<operator>.arithmeticShiftRight" if b >= 0 && b < 31 => Some(a >> b.toInt)
            case "<operator>.and" => Some(a & b)
            case "<operator>.or" => Some(a | b)
            case "<operator>.xor" => Some(a ^ b)
            case _ => None
          }
          case _ => None
        }
      case _ => None
    }
    v.filter(_.isValidInt)
  }

  /** Every enumerator of the analysed C sources: name -> (file, value if known). An unknown
    * value makes the implicit ones after it unknown too. */
  lazy val cEnumerators: Map[String, List[(String, Option[BigInt])]] =
    cpg.typeDecl.l.filter(td => cFile(td.filename) && isEnumDecl(td)).flatMap { td =>
      val inits: Map[String, AstNode] = td.astChildren.isMethod.ast.isCall
        .filter(c => callName(c) == "<operator>.assignment").l
        .flatMap(c => kidsOf(c) match {
          case (lhs: Identifier) :: rhs :: Nil => Some(lhs.name -> rhs)
          case _ => None
        }).toMap
      var next: Option[BigInt] = Some(BigInt(0))
      var seen = Map.empty[String, BigInt]
      td.member.l.sortBy(_.order).map { mm =>
        val rest = mm.code.trim.stripPrefix(mm.name).trim
        val value =
          if (!mm.code.trim.startsWith(mm.name)) None
          else if (rest.isEmpty) next
          else if (rest.startsWith("=")) inits.get(mm.name).flatMap(cEnumEval(_, seen.get))
          else None
        value.foreach(v => seen += mm.name -> v)
        next = value.map(_ + 1).filter(_.isValidInt)
        mm.name -> ((td.filename, value))
      }
    }.groupBy(_._1).map { case (k, v) => k -> v.map(_._2) }

  /** The file's own enumerator of that name, else the headers' if they all agree. */
  def cEnumConstant(file: String, name: String): Option[CxxConst] = {
    val all = cEnumerators.getOrElse(name, Nil)
    val here = all.filter(_._1 == file)
    val found =
      if (here.nonEmpty) here
      else if (globalTypes.contains(name)) Nil
      else all.filter(_._1.endsWith(".h"))
    found.map(_._2).distinct match {
      case List(Some(v)) => Some(CxxConst(v, "i32"))
      case _ => None
    }
  }

  /** A bare read of a named C++ constant, as its value; None leaves the read as it was. */
  def cxxConstRead(i: Identifier): Option[ujson.Obj] = cxxConstOf(i).map(c => intLit(c.v))

  /** The constant `A::k` (a fieldAccess on a class name `A`) denotes, if it is one. */
  def cxxConstFieldOf(c: Call): Option[CxxConst] = kidsOf(c) match {
    case (base: Identifier) :: (f: FieldIdentifier) :: Nil
        if callName(c) == "<operator>.fieldAccess" && cxxFileName(c.method.filename) &&
           !cxxDeclaredLocal(base) =>
      cxxNamedClass(base.name, c.method.fullName).flatMap(td => cxxMemberConst(td, f.canonicalName, 0))
    case _ => None
  }

  /** `A::k` read as the constant's value. */
  def cxxConstField(c: Call): Option[ujson.Obj] = cxxConstFieldOf(c).map(v => intLit(v.v))

  /** The real, untruncated source text of a TypeDecl's own declaration --
    * `TypeDecl.code` is not reliable for this (see `fileLines`'s own doc
    * comment). Reads a generous, bounded window (300 lines) forward from the
    * TypeDecl's own starting line -- comfortably more than any real struct/
    * union declaration in this corpus, and cheap since whole-file reads are
    * cached per file, not re-read per TypeDecl. */
  def typeDeclSourceWindow(td: TypeDecl): String = {
    val lines = fileLines(td.filename)
    val start = (td.lineNumber.map(_.intValue).getOrElse(1) - 1).max(0)
    lines.slice(start, start + 300).mkString("\n")
  }

  /** Resolve a raw array-size expression (the bracket contents Joern preserved
    * verbatim) against the declaring file's own macro table -- `IDENT`,
    * `IDENT + INTEGER`, or `IDENT - INTEGER` only. Anything else (a `sizeof`, a
    * multi-term expression, an identifier not in this file's own table) yields
    * `None`, leaving the declaration exactly where it is today. */
  def resolveMacroArraySize(sizeExpr: String, filePath: String): Option[Int] =
    macroSizeExpr.findFirstMatchIn(sizeExpr.trim).flatMap { m =>
      fileDefines(filePath).get(m.group(1)).map { base =>
        Option(m.group(2)).map(_.filterNot(_.isWhitespace)) match {
          case Some(s) if s.startsWith("+") => base + s.drop(1).toInt
          case Some(s) if s.startsWith("-") => base - s.drop(1).toInt
          case _                            => base
        }
      }
    }

  /** `009-reduce-remaining-holes-4`: a real, confirmed-live BUILD-BREAKING
    * regression, not a hypothetical -- `boxFieldsExpr`'s nested-array encoding
    * (one `List.cons`-style JSON entry per element) put an 8,192-element
    * `boxFields` literal into ONE function's own generated Lean term
    * (`sqlite3_vfslog_new`, a real full-corpus function whose struct has an
    * 8KB buffer member), and Lean's elaborator hit `maximum recursion depth`
    * on it, taking the WHOLE MODULE's build down (every function whose own
    * definition references the failed one also fails to compile) -- a materially
    * worse failure than a plain hole, since a hole degrades ONE function's own
    * translation while this took out compilation entirely. `boxedArrays` (the
    * pre-existing plain-local-array mechanism) has no analogous cap either, and
    * apparently has never hit this in practice -- plausibly because a boxable
    * LOCAL array this large is rare; a STRUCT MEMBER buffer sized for I/O
    * (`char buf[4096]`/`[8192]`, common in this exact codebase) is not nearly
    * as rare, which is exactly why this surfaced here first. Capped well below
    * where it broke, not merely just under it -- this bound has no principled
    * derivation from `maxRecDepth` (that value scales with FUNCTION COUNT, an
    * unrelated axis this feature's own per-array recursion depth was never
    * accounted against), so it is deliberately conservative rather than tuned
    * to the exact failure threshold. */
  // `010-reach-90pct-hole-free` US1/US5: the root cause was never the SIZE of
  // the array -- it was the REPRESENTATION. `boxFieldsExpr`'s own unit-filled
  // numeric-range case (`(0 until n).map(_.toString).toList`, used by BOTH
  // this array-member mechanism and `boxedArrays` below) rendered as a
  // LITERAL Lean list of N pairs, which elaborates as N nested cons cells --
  // exactly the mechanism `Autoform/Generated/IdentityCast.lean`'s own
  // top-of-file comment already documents for a completely different list
  // (`funcs := [...]`), and exactly what raising this cap to 256 traded one
  // failure (`maxRecDepth`) for another (OOM) instead of fixing, per the
  // history below. `boxRangeExpr` (this file, search "boxFieldsRange") emits
  // a COMPUTED list (`List.range n |>.map ...`) instead of a literal one for
  // this exact always-unit-filled shape -- a Lean term of CONSTANT size
  // regardless of `n`. Confirmed live via a standalone experiment
  // (`Autoform/Generated/ArrayRepExperiment.lean`): the literal form fails at
  // n=8,192 with the identical `maximum recursion depth` error this cap was
  // built to avoid; the computed form elaborates AND evaluates cleanly at
  // the SAME n, with Lean's default `maxRecDepth`, no increase needed. The
  // cap below is now a generous SANITY bound only (a corrupted/absurd macro
  // resolving to something unreasonable), not a load-bearing architectural
  // limit -- see `boxRangeExpr`'s own doc comment for the full argument.
  //
  // History kept for context: originally 64, tried raising to 256 (still two
  // orders of magnitude below the 8,192-element size that broke the build
  // via `maxRecDepth`) -- on the full corpus, combined with this same
  // session's own `CPP_DEFINES` fix (which alone grew the corpus by 334
  // previously-invisible functions), 256 pushed a DIFFERENT resource limit:
  // the Lean build was SIGKILL'd (exit 137, an OOM kill) rather than hitting
  // a recursion-depth error -- reverted to 64 at the time rather than tune a
  // value between the two under that push's own time budget, since the cap
  // itself was never the right fix.
  val maxBoxableArraySize = 1000000

  /** the literal-integer-or-resolvable-macro size of a bare type string, for
    * `boxedStructs`' array-typed MEMBER candidates -- mirrors `boxedArrays`' own
    * inline two-step fallback (`arrayShape` first, then `arrayShapeAny` +
    * `resolveMacroArraySize` on the same bracket contents) exactly, kept as its
    * own top-level `def` rather than touching that already-proven, unrelated
    * call site under this push's own time budget. `None` for a resolved size
    * above `maxBoxableArraySize` -- see that val's own doc comment. */
  def arraySizeOf(ty: String, filePath: String): Option[Int] = {
    val bt = bareType(ty)
    arrayShape.findFirstMatchIn(bt).map(_.group(2).toInt)
      .orElse(arrayShapeAny.findFirstMatchIn(bt).flatMap(mt => resolveMacroArraySize(mt.group(2), filePath)))
      .filter(_ <= maxBoxableArraySize)
  }

  /** `009-reduce-remaining-holes-4`: every NAME this corpus's own source defines as
    * a function-pointer typedef (`typedef RETTYPE (*NAME)(ARGS...);`) -- confirmed
    * live to matter for `memberSizeofBytes`: `os_unix.c`'s own `struct unix_syscall
    * { ...; sqlite3_syscall_ptr pCurrent; sqlite3_syscall_ptr pDefault; }` has two
    * members of this exact shape, and `isPointerType`/`sizeofBytes` recognize a
    * pointer only from a literal `*` in the type's OWN spelling -- correct for a
    * plain `T*`, but a function-pointer TYPEDEF's name carries no `*` at its own
    * use site (the `*` is hidden inside the typedef's own definition), so every
    * member of this shape silently failed, taking the whole aggregate's `sizeof`
    * down with it (`op:sizeOf:opaque-type`) even though every OTHER member
    * resolved fine. Same root cause `009`'s own earlier fix hit for a CAST target
    * (`sqlite3_destructor_type`) -- fixed there narrowly (a `MethodRef` operand's
    * own identity), fixed here narrowly too: a whole-corpus, one-time text scan
    * (not per-file, since the typedef is typically declared in a DIFFERENT file,
    * usually a shared header, than wherever it is USED as a member type) for the
    * `(*NAME)(` declarator shape, reusing `fileLines`'s own cache so each file is
    * still read exactly once regardless of how many typedefs it defines. A name
    * this cannot find is simply absent from the set and falls through to the
    * existing (correctly negative) `sizeofBytes` answer, unchanged. */
  lazy val functionPointerTypedefNames: Set[String] = {
    val pat = """typedef\b[^;{}]*?\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\(""".r
    cpg.file.name.l.filterNot(_ == "<empty>").distinct.flatMap { fname =>
      try pat.findAllMatchIn(fileLines(fname).mkString("\n")).map(_.group(1)).toList
      catch { case _: Exception => Nil }
    }.toSet
  }

  /** `005-sizeof-constant-folding`: byte count of a `sizeof` operand's type, trying
    * each resolvable shape in turn. The ARRAY check MUST run before the pointer
    * check, not after: `isPointerType` (used elsewhere in this file for the
    * genuinely correct reason that an array decays to a pointer in expression
    * context) would otherwise classify `char[16]` as pointer-shaped and silently
    * return the POINTER width instead of the array's actual size -- a wrong
    * answer, not merely a missed case. Found and fixed before any code shipped, by
    * reading `isPointerType`'s own definition rather than assuming shape checks
    * commute. */
  // `010-reach-90pct-hole-free`: an EMPTY-bracket array type (`T[]`, size
  // determined by the array's own initializer list, not stated in the type
  // itself -- SQLite's own recurring `static const struct {...} table[] =
  // {...};` local dispatch-table idiom) must NOT fall through to the
  // generic `isPointerType` branch below -- confirmed live as a genuine
  // SILENT-WRONG-ANSWER bug, not merely a missed case: `isPointerType`'s own
  // regex matches ANY bracket pair, including an empty one
  // (`addrKind("const[]") == "pointer"` for `sqlite3JoinType`'s own
  // `aKeyword[]`), so `sizeof(aKeyword)` was silently returning a POINTER's
  // own byte width instead of the array's real size -- succeeding with the
  // wrong number, never holing at all. `arrayShape` (just above) already
  // handles the case where a real element count IS present in the type
  // string; this shape has none to multiply by, so it must stay unresolved
  // here -- honestly `None`, not a silent guess -- unless a more specific
  // resolver at the call site (reading the array's own declaration text
  // directly) can do better.
  def sizeofBytes(ty: String): Option[Int] = bareType(ty) match {
    case arrayShape(elem, n) => sizeofBytes(elem).map(_ * n.toInt)
    case t if functionPointerTypedefNames.contains(t) => pointerSizeofBytes
    case t if t.endsWith("[]") => None
    case _                   => scalarSizeofBytes(ty).orElse(if (isPointerType(ty)) pointerSizeofBytes else None)
  }

  /** Is the target of a cast a pointer or a reference?
    *
    * This cannot be decided from `typeFullName` alone, and the failure was live: for
    * `reinterpret_cast<uint8_t*>(address)` the C++ frontend records the type-ref node's
    * `typeFullName` as `uint8_t`, with the `*` surviving only in the node's `code`. Read
    * from the type alone, a **pointer reinterpretation became an 8-bit truncation** —
    * `v8::base::PageAllocator::ReleasePages` translated `reinterpret_cast<uint8_t*>(addr)
    * + new_size` as `wrap u8 addr + new_size`, which is well-typed, hole-free, and
    * silently wrong arithmetic. Exactly the class of bug the ledger exists to make
    * impossible, so the surface syntax is consulted as well and a `*`, `&` or `[]` in the
    * written type sends the cast to the address hole where it belongs. */
  /** `010-reach-90pct-hole-free`: ALSO recognizes a cast whose TARGET type is a
    * known function-pointer TYPEDEF (`functionPointerTypedefNames`) as a
    * pointer cast -- `(sqlite3_destructor_type)someExpr` has no `*` ANYWHERE
    * in its own source spelling (the pointer-ness is hidden inside the
    * typedef's own `typedef void (*sqlite3_destructor_type)(void*);`
    * definition), so neither of this function's existing two checks
    * (`isPointerType`'s own literal-`*` requirement, or `tref.code`'s own
    * literal-`*`/`&`/`[]` text check) could ever recognize it -- the cast
    * fell all the way through to the non-pointer (`resolveIntType`/
    * `addrKind`) branch instead, which then correctly found no integer width
    * for a genuinely POINTER-shaped target and holed on `op:cast:opaque-type`.
    * Live-sampled as the single largest `op:cast:opaque-type` sub-pattern
    * (10 of ~50 distinct local occurrences). `functionPointerTypedefNames`
    * is already the file's own proven, whole-program-scanned set of GENUINE
    * function-pointer typedef names (built for `memberSizeofBytes`'s
    * identical gap, an earlier push) -- reused verbatim, not re-derived. */
  def castTargetIsPointer(tref: AstNode, ty: String): Boolean =
    isPointerType(ty) || functionPointerTypedefNames.contains(bareType(ty)) ||
    (!typeAliases.contains(bareType(ty)) && stubPointer(bareType(ty))) || {
      val c = bareType(tref.code)
      c.endsWith("*") || c.endsWith("&") || c.matches(""".*\[.*\]""")
    }

  /** `011-reach-80pct-structural-rework` US2: an integer literal (`-1`, `0x7f`, `5`) used as an
    * OPAQUE SENTINEL pointer value -- SQLite's `SQLITE_TRANSIENT` (`(sqlite3_destructor_type)-1`),
    * `SIG_ERR`-style `(handler_t)-1`, `MAP_FAILED`-style `(void*)-1`. Translated as the integer
    * itself: two sentinels compare equal exactly when their literals do, it never equals a
    * real object reference or the null value (`Val.unit`), and any dereference of it is stuck
    * (a dynamic hole), so nothing unsound is claimed. Returns None for anything that is not a
    * plain (optionally negated) integer literal. Callers must ALSO restrict the cast target
    * (`sentinelPointerTarget`): pointer arithmetic on such a value would need element-size
    * scaling, which an integer does not do. */
  def pointerSentinelLiteral(n: AstNode): Option[BigInt] = {
    def lit(l: Literal): Option[BigInt] = {
      val c = l.code.trim.replaceAll("""[uUlL]+$""", "")
      if (c.matches("""\d+""")) Some(BigInt(c))
      else if (c.matches("""0[xX][0-9a-fA-F]+""")) Some(BigInt(c.drop(2), 16))
      else None
    }
    n match {
      case l: Literal => lit(l)
      case c: Call if c.methodFullName == "<operator>.minus" || c.methodFullName == "<operator>.unaryMinus" =>
        kidsOf(c) match {
          case List(l: Literal) => lit(l).map(v => -v)
          case _ => None
        }
      case _ => None
    }
  }

  /** Cast targets whose sentinel values are only ever compared/passed, never offset:
    * function-pointer typedefs (arithmetic is illegal C) and `void*` (compared, e.g. `MAP_FAILED`). */
  def sentinelPointerTarget(tty: String): Boolean =
    functionPointerTypedefNames.contains(bareType(tty)) || bareType(tty) == "void*"

  /** `011-reach-80pct-structural-rework` US1: is `ty` a pointer to a BYTE-sized or untyped
    * pointee (`char`, `unsigned char`/`u8`/`int8_t`, `void`)? Interior pointers count ELEMENTS, so
    * `p + n` is only `n` bytes when the underlying array is itself an array of bytes. Byte pointers
    * are exactly where C reinterprets memory (`(u8*)pObj + n`, `void*` laundering), so arithmetic on
    * them stays refused; arithmetic on a typed non-byte pointer is the ordinary element step. */
  /** Spec 011 W2 (research.md §31): a C expression of byte-pointer type (`char*`, a `char`
    * array decaying to one, `signed/unsigned char*`, `u8*`/`i8*`, `void*`), whose `+`, `-`,
    * ordering and equality are routed through `ptrAdd`/`ptrDiff`/`ptrCmp` with element size
    * 1. Soundness does not rest on this static guess: those operations check at run time
    * that the object pointed into is an array of 1-byte elements (`Expr.tagElem`). */
  def bytePtrExpr(n: AstNode): Boolean = plainCFile && (isCString(n) || {
    val t = bareType(staticTypeOf(n))
    isPointerType(t) && { val pt = t.dropRight(1); pt == "void" || resolveIntType(pt).exists(w => w == "u8" || w == "i8") }
  } || (n match {
    // C 6.5.6p8: a pointer plus or minus an integer has the pointer's type.
    case c: Call if kidsOf(c).size == 2 &&
        Set("<operator>.addition", "<operator>.subtraction").contains(callName(c)) =>
      val List(a, b) = kidsOf(c)
      def intLike(x: AstNode) = !isPointerType(bareType(staticTypeOf(x))) && !isCString(x) && !bytePtrExpr(x)
      (bytePtrExpr(a) && intLike(b)) || (callName(c) == "<operator>.addition" && bytePtrExpr(b) && intLike(a))
    case _ => false
  }))
  def nameE(x: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> x)
  def ptrAddE(p: ujson.Value, k: ujson.Value, size: Int): ujson.Obj =
    ujson.Obj("k" -> "ptrAdd", "a" -> p, "b" -> k, "size" -> size)
  def negE(e: ujson.Value): ujson.Obj = ujson.Obj("k" -> "unop", "op" -> "-", "a" -> e)
  /** `p + n`, `n + p`, `p - n`, `p - q` and the six comparisons on byte pointers. None for a
    * shape that is not one of those (left to the existing refusal). */
  def bytePointerOp(mfn: String, kids: List[AstNode]): Option[ujson.Obj] = {
    // A byte cursor tracked by `strCursorParams` keeps its BASE in its own binding and its
    // position in `<name>$off`, so its binding is not the pointer value: an operand that
    // mentions one is left to the cursor-specific lowering (or its refusal).
    def mentionsCursor(n: AstNode): Boolean =
      (n :: n.ast.l).exists {
        case i: Identifier => strCursorParams.contains(localName(i.name))
        case _             => false
      }
    if (kids.size != 2 || kids.exists(mentionsCursor)) None
    else {
      val List(a, b) = kids
      val (pa, pb) = (bytePtrExpr(a), bytePtrExpr(b))
      val ptrish = (n: AstNode) => bytePtrExpr(n) || isPointerType(bareType(staticTypeOf(n)))
      mfn match {
        case "<operator>.addition" if pa && !ptrish(b) => Some(ptrAddE(expr(a), expr(b), 1))
        case "<operator>.addition" if pb && !ptrish(a) => Some(ptrAddE(expr(b), expr(a), 1))
        case "<operator>.subtraction" if pa && pb =>
          Some(ujson.Obj("k" -> "ptrDiff", "a" -> expr(a), "b" -> expr(b), "size" -> 1))
        case "<operator>.subtraction" if pa && !ptrish(b) => Some(ptrAddE(expr(a), negE(expr(b)), 1))
        case op if binops.get(op).exists(Set("<", "<=", ">", ">=", "==", "!=").contains) &&
                   (pa || pb) && ptrish(a) && ptrish(b) =>
          Some(ujson.Obj("k" -> "ptrCmp", "op" -> binops(op), "a" -> expr(a), "b" -> expr(b), "size" -> 1))
        case _ => None
      }
    }
  }

  def byteLikePointer(ty: String): Boolean = {
    val t = bareType(ty)
    isPointerType(t) && {
      val pointee = t.dropRight(1)
      pointee == "void" || pointee == "ANY" || isCStringType(t) ||
        resolveIntType(pointee).exists(w => w == "u8" || w == "i8")
    }
  }

  /** `007-reduce-remaining-holes-2` US3: is a cast's OPERAND (as opposed to its target,
    * `castTargetIsPointer` above) itself pointer-shaped -- i.e. is reinterpreting it as a
    * different pointer type a representation-preserving no-op under `Autoform.Core`'s
    * heap model?
    *
    * Confirmed sound by reading `Semantics.lean`'s `derefIref`/`irefIndex`/`irefField`
    * directly (research.md US3): dereferencing a `Val.iref`/`Val.ref` resolves purely via
    * the object's address and a selector fixed when that value was produced -- never by
    * the casting expression's compile-time target type. So if the operand already
    * evaluates to a pointer-shaped value, the cast changes nothing observable and can be
    * dropped.
    *
    * Two ways an operand is confirmed pointer-shaped: its own static type is ALSO a
    * pointer type (mirrors `castTargetIsPointer`'s own `isPointerType` check, just aimed
    * at the other side of the cast), or it is a direct `&expr` -- an address-of
    * expression is a pointer/reference value by construction regardless of what type
    * inference reports for it, and `expr()`'s own `<operator>.addressOf` handling already
    * correctly resolves every such case on its own terms (a boxed array/struct interior
    * pointer, an aggregate identity, a function identity, or -- if none of those apply --
    * its own honestly-labeled `op:addressOf:*` hole, which then correctly propagates as
    * this cast's own translation too, exactly as it should).
    *
    * An operand that is neither -- most commonly an integer literal or arithmetic
    * expression, e.g. `(int*)0` -- has no `Ref`/`iref` to pass through: `Autoform.Core`
    * has no representation for "a pointer to an arbitrary, non-heap-allocated address",
    * so this MUST NOT be folded into the identity translation (see the
    * `op:cast:pointer:int-to-pointer` branch in `callExpr`, below). */
  /** `010-reach-90pct-hole-free`: opaque-pointer TYPEDEFS whose own name never
    * ends in `*` -- `isPointerType`'s own regex, matched against Joern's
    * UNRESOLVED typedef name rather than its (unavailable) underlying type,
    * cannot recognize these on its own. TCL's own `ClientData` (`typedef void
    * *ClientData;`, the standard "opaque callback data" idiom every TCL
    * extension function in this corpus's own `test/`/`tool/` trees receives)
    * is the one confirmed live to matter: `getDbPointer`'s own `(struct
    * SqliteDb*)cmdInfo.objClientData`, `incrblobInput`'s own `(IncrblobChannel
    * *)instanceData`, and many siblings. A small, explicit allowlist,
    * deliberately -- NOT folded into `isPointerType` itself, which is used far
    * more broadly across this file for purposes where guessing a typedef is
    * secretly a pointer carries more risk than it does for this one, narrow,
    * cast-operand-only question. */
  val opaquePointerTypedefs = Set("ClientData")
  def isKnownOpaquePointerTypedef(ty: String): Boolean =
    opaquePointerTypedefs.contains(bareType(ty).replace("const", "").trim)

  /** `010-reach-90pct-hole-free`: `objClientData`, Tcl's OWN `Tcl_CmdInfo.
    * objClientData` field name -- confirmed live to matter across SIX
    * near-identical sites (`getDbPointer`, `get_sqlite_pointer`,
    * `test_enable_load`, `test_load_extension`, `test_register_dbstat_vtab`,
    * `test_vfslog`, all `(struct SqliteDb*)cmdInfo.objClientData`) that
    * `isKnownOpaquePointerTypedef` alone cannot reach: the OPERAND here is a
    * FIELD ACCESS (`cmdInfo.objClientData`), not a bare name, and `Tcl_CmdInfo`
    * is not a struct this corpus's own parse can see at all (`<tcl.h>` is
    * outside its scope), so `staticTypeOf` on the field access itself resolves
    * to nothing -- there is no TYPE to check against the typedef allowlist
    * with. The FIELD NAME alone is the only signal available, and it is a
    * specific enough one (Tcl's own public API struct, not a generic word) to
    * trust the same way `opaquePointerTypedefs` trusts `ClientData` by name. */
  val opaquePointerFieldNames = Set("objClientData")
  def isKnownOpaquePointerField(n: AstNode): Boolean =
    asField(n).exists { case (_, field) => opaquePointerFieldNames.contains(field) }

  /** `010-reach-90pct-hole-free`: a call to a function KNOWN to return a
    * pointer, even though it is external/unresolved (its own header is not in
    * this corpus's parsed scope, so Joern cannot report its return type at
    * all). Sound for the SAME reason `castOperandIsPointerShaped`'s own
    * `<operator>.addressOf` case already is: Core NEVER actually executes an
    * unresolved call (this session's own escape-analysis relaxation --
    * "THE BIG ONE" -- already established this precisely), so the call's own
    * translation is ALREADY nothing stronger than a dynamic hole regardless of
    * what surrounds it; passing that same (already-as-weak-as-it-gets) value
    * through an outer cast removes a REDUNDANT static hole without adding any
    * risk the call's own translation did not already carry. A small, explicit
    * table (matching `knownAllocators`' own precedent) -- TCL's own allocator
    * (`Tcl_Alloc`, `ckalloc`) and string/byte-array accessors (all documented
    * to return `char*`/`unsigned char*`), confirmed live across many real
    * `test/`/`tool/` functions (`DbObjCmd`, `createIncrblobChannel`,
    * `dbPrepareAndBind`, `hexio_get_int`, ...). Deliberately NOT "any
    * unresolved call" -- a call this table does not list simply keeps its
    * existing hole, the same safe default every other unlisted-name fallback
    * in this file already uses. */
  val knownPointerReturningExternalCalls = Set(
    "Tcl_Alloc", "ckalloc", "malloc", "Tcl_AttemptAlloc",
    "Tcl_GetString", "Tcl_GetByteArrayFromObj", "Tcl_GetChannelName", "Tcl_GetStringFromObj",
    "Tcl_GetHashValue", "Tcl_GetHashKey"
  )
  def isKnownPointerReturningCall(n: AstNode): Boolean = n match {
    case call: Call => knownPointerReturningExternalCalls.contains(callName(call))
    case _ => false
  }

  /** `010-reach-90pct-hole-free`: `basePtr + n` / `basePtr - n` -- pointer
    * arithmetic is pointer-shaped BY C's OWN language rules regardless of
    * whether Joern's own type inference agrees (confirmed live: it often does
    * not, for the identical "no visibility into the real declaration" reason
    * the OTHER cases here exist). Checked recursively (`castOperandIsPointerShaped`
    * calling back into itself through this), so a chain (`(u8*)p + a + b`) or a
    * cast-wrapped base (`((u8*)pSorter) + sz`) both resolve through the SAME
    * one rule rather than needing a separate case per shape. Confirmed live as
    * SQLite's own recurring "sub-allocate several objects from one malloc'd
    * block, use pointer arithmetic to find each one's start" idiom:
    * `sqlite3VdbeExec`'s own `(Mem*)((u8*)pCtx + nAlloc)`,
    * `sqlite3VdbeSorterInit`'s own `(KeyInfo*)((u8*)pSorter + sz)`,
    * `sqlite3WhereBegin`'s own `(WhereLoop*)(((char*)pWInfo)+nByteWInfo)`, and
    * `sqlite3RowSetInit`'s own `(struct RowSetEntry*)(ROUND8(sizeof(*p)) +
    * (char*)p)` (addition commutes; the pointer-shaped operand can be on
    * either side). Only ONE side needs to be confirmed pointer-shaped -- C
    * itself does not allow pointer+pointer, so if either operand already is
    * one, the other is necessarily the integer offset. */
  def arithOperandIsPointerShaped(n: AstNode): Boolean = n match {
    case c: Call if callName(c) == "<operator>.addition" || callName(c) == "<operator>.subtraction" =>
      kidsOf(c) match {
        case List(a, b) => castOperandIsPointerShaped(a) || castOperandIsPointerShaped(b)
        case _ => false
      }
    case _ => false
  }

  /** `010-reach-90pct-hole-free`: is `operand` ITSELF a pointer cast, read off
    * its type-ref's own SOURCE TEXT rather than `staticTypeOf` -- confirmed
    * live that a `<operator>.cast` CALL node's `typeFullName` (what
    * `staticTypeOf` falls back to for a Call it has no other case for) drops
    * the pointer depth entirely for a cast used as a SUB-expression:
    * `(u8*)pCtx`'s own Call node reports `typeFullName = "u8"`, not `"u8*"`,
    * and its TYPE-REF child's `typeFullName` has the IDENTICAL gap -- this is
    * why `sqlite3VdbeExec`'s own `(Mem*)((u8*)pCtx + nAlloc)` still holed
    * after the pointer-arithmetic fix that was specifically built for this
    * shape (`arithOperandIsPointerShaped`, which asks `castOperandIsPointerShaped`
    * on each side of the `+`, which in turn asks `staticTypeOf`). Mirrors
    * `castTargetIsPointer`'s own established technique one level up: reads the
    * type-ref's `.code` (source text, "u8*" exactly as spelled) instead of any
    * `typeFullName`. Deliberately NOT a fix to `staticTypeOf` itself: tried
    * first and reverted after a live corpus re-export showed a net
    * REGRESSION (holeFree 2806 -> 2792) -- `cstr:pointer-arith`'s own,
    * unrelated pointer-arithmetic-soundness check also consults
    * `staticTypeOf` on `+`/`-` operands, and making casts resolve correctly
    * there flipped many ordinary-looking additions into a hole they
    * previously escaped by having an (incorrectly) non-pointer operand type.
    * Scoping the fix to exactly this one predicate keeps the blast radius to
    * the cast-operand question it was diagnosed for. */
  def castOperandIsItselfPointerCast(operand: AstNode): Boolean = operand match {
    case c: Call if callName(c) == "<operator>.cast" =>
      kidsOf(c) match {
        case List(tref, _) => castTargetIsPointer(tref, staticTypeOf(tref))
        case _ => false
      }
    case _ => false
  }

  /** `010-reach-90pct-hole-free`: unwraps any number of `<operator>.cast`
    * layers around `n`, returning the innermost non-cast expression --
    * `(volatile u32**)&aShare` and `&aShare` are the IDENTICAL runtime value,
    * the cast merely spelling out the type C requires at THIS call site's
    * parameter, so a call-site-argument classifier asking "is this an
    * address-of expression" should see straight through it, exactly the same
    * "a pointer-to-pointer cast is a transparent pass-through" reasoning
    * `castOperandIsPointerShaped`/`isIrefExpr` already rely on elsewhere in
    * this file for a different question. Confirmed live as a real, load-
    * bearing gap: `walIndexPage`'s own `volatile u32 **ppPage` parameter
    * failed EVERY whole-program closure proof (`closedOutParam`,
    * `closedIrefOutParam`) outright because exactly one of its four call
    * sites spells its argument `(volatile u32**)&aShare` -- a cast the
    * existing `case addr: Call if addr.methodFullName ==
    * "<operator>.addressOf"` match could never see past, poisoning the
    * OTHERWISE-safe parameter (and, via `Fwd`/`wideClosedIrefParam`'s own
    * forwarding, every caller that forwards it onward too) over a detail
    * with no bearing on the argument's actual runtime shape. */
  def unwrapCastLayers(n: AstNode): AstNode = n match {
    case c: Call if callName(c) == "<operator>.cast" =>
      kidsOf(c) match {
        case List(_, operand) => unwrapCastLayers(operand)
        case _ => n
      }
    case _ => n
  }

  def castOperandIsPointerShaped(operand: AstNode): Boolean =
    isPointerType(staticTypeOf(operand)) || isOp(operand, "<operator>.addressOf") ||
    isKnownOpaquePointerTypedef(staticTypeOf(operand)) || isKnownPointerReturningCall(operand) ||
    isKnownOpaquePointerField(operand) || castOperandIsItselfPointerCast(operand) ||
    arithOperandIsPointerShaped(operand)

  /** `char` is deliberately absent from `intTypeNames`: its signedness is
    * implementation-defined, so `static_cast<char>(300)` has no standard-mandated value.
    * Naming it separately keeps the hole label specific instead of guessing a sign. */
  def isArithType(ty: String): Boolean =
    intTypeNames.contains(bareType(ty)) || modelDependentNames.contains(bareType(ty))

  /** Aggregates — struct, union, class — for which the CPG carries **positive
    * evidence**: a TypeDecl that has members, or (C++) one that has methods.
    *
    * The test has to be positive. The tempting rule is "not a pointer and not a number,
    * therefore a struct", and it is wrong in the dangerous direction: `loff_t`, `s64` and
    * every other kernel scalar typedef would pass it, and `&some_s64` would then
    * translate to the identity — a well-typed program silently aliasing a number as an
    * object. That is the exact failure mode this ledger exists to prevent, so a type we
    * merely *cannot classify* gets its own hole label (`opaque-type`) rather than the
    * benefit of the doubt. */
  // `009-reduce-remaining-holes-4`: `stripDuplicateSuffix` -- WITHOUT this,
  // `aggregateNames` has exactly the same bug `memberTypes` was already fixed
  // for (its own doc comment has the full report): Joern's C frontend emits
  // MULTIPLE `TypeDecl`s per struct when it parses the same declaration more
  // than once across translation units, and the PLAIN, un-suffixed name is
  // often the one with ZERO members, while a `<duplicate>N` sibling carries
  // the real member list. `ds` (below) correctly includes that member-bearing
  // duplicate, but without stripping its suffix here, `aggregateNames` gains
  // an entry like `"Btree<duplicate>1"` while every real USE SITE in the
  // program spells the type as plain `"Btree"` -- so the set never actually
  // contains the name any lookup would ever ask for, and `isClassType`
  // (this whole file's single aggregate-recognition gate, feeding `addrKind`,
  // `boxedStructs`, `pointerStructFieldOperand`, `fieldReceiverAggregateType`,
  // and everything built on any of those) falls through to `false` for a
  // struct this really does know the full layout of. A real, live,
  // previously-undiagnosed gap, not a hypothetical: found while diagnosing
  // `op:cast:opaque-type` (778), whose own doc comment names exactly this
  // "type gap, not a semantics gap" as its reason for existing.
  lazy val aggregateNames: Set[String] = {
    val ds = cpg.typeDecl.l.filter(td => td.member.nonEmpty || td.method.nonEmpty)
    (ds.map(_.fullName) ++ ds.map(_.name)).map(n => bareType(stripDuplicateSuffix(n))).toSet ++ fieldOwnerTypes
  }

  /** Types the *program itself* selects a field off. `x.f` or `p->f` is a proof that `x`
    * is an aggregate that no type table is needed to supply, and on the kernel it is the
    * evidence that actually exists: Joern records 4,892 TypeDecls for `lib/` but members
    * for only 753 of them, so a members-only test calls most real structs unknown.
    * Field selection is derived from the code, not from the frontend's type recovery,
    * which is exactly why it survives where the type table does not. */
  lazy val fieldOwnerTypes: Set[String] =
    cpg.call.l.filter(c => fieldOps.contains(callName(c))).flatMap { c =>
      val ks = c.astChildren.collect { case a: AstNode => a }.l
      if (ks.size < 2) None
      else {
        val t = bareType(nodeType(ks(ks.size - 2)))
        val bare = t.reverse.dropWhile(_ == '*').reverse
        if (bare.isEmpty || bare == "ANY") None else Some(bare)
      }
    }.toSet

  val nonClassScalars = Set("ANY", "void", "bool", "char", "float", "double", "")

  /** Kernel and C scalar typedefs beyond `intTypeNames`, named so that `&x` on one of
    * them is reported as `scalar` (a location model would fix it) rather than as
    * `opaque-type` (better types would fix it). */
  val scalarTypedefs = Set(
    "s8", "s16", "s32", "s64", "u8", "u16", "u32", "u64", "loff_t", "ssize_t",
    "off_t", "gfp_t", "pid_t", "uid_t", "gid_t", "dev_t", "sector_t", "phys_addr_t",
    "dma_addr_t", "resource_size_t", "cycles_t", "ktime_t", "wchar_t", "intptr_t",
    "longdouble", "signedlong", "unsignedlong", "longunsigned", "int128_t", "__u8",
    "__u16", "__u32", "__u64", "__s8", "__s16", "__s32", "__s64", "__be16", "__be32",
    "__be64", "__le16", "__le32", "__le64", "bool_t", "size_type",
    // `010-reach-90pct-hole-free` US2: SQLite's own `typedef uintptr_t/u32/u64 uptr;`
    // (sqliteInt.h, picked per data-model bitness) -- live-CPG-confirmed as the
    // single most frequent unresolved cast target in the corpus (137 sites,
    // `sqlite3DbMallocSize`/`isLookaside`/etc.'s pointer-as-integer bounds checks,
    // e.g. `((uptr)p) < (uptr)(db->lookaside.pTrueEnd)`), sitting right next to its
    // already-handled siblings `u8`/`u16`/`u32`/`u64` above -- simply never added
    // when those were. `uintptr_t` itself was missing too, right next to the
    // already-present `intptr_t` (its signed counterpart) two lines up.
    "uptr", "uintptr_t"
  )

  /** The type is an aggregate, so `&it` is the identity: a Core class instance already
    * *is* a heap address, and taking its address changes nothing. */
  def isClassType(ty: String): Boolean = {
    val raw = ty.replace("const ", "").replace("volatile ", "").trim
    val b   = bareType(ty)
    if (isPointerType(b) || isArithType(b) || nonClassScalars.contains(b) ||
        scalarTypedefs.contains(b)) false
    // Joern's C frontend spells the tag in the type name (`unioncodetag_ref`), which is
    // conclusive evidence on its own.
    else raw.startsWith("struct") || raw.startsWith("union") || raw.startsWith("class") ||
         aggregateNames.contains(b)
  }


  /** `011-reach-80pct-structural-rework` US1: is `n` a pointer whose pointee is a SCALAR or
    * another POINTER -- the shapes `Expr.derefIref`/`Stmt.setDerefIref` can now evaluate on
    * either an interior pointer (`Val.iref`) or a bare reference to a scalar box (`Val.ref`,
    * what `&x` of a boxed scalar local is)? This replaces having to PROVE statically which of
    * the two `p` will hold (the `ptrAliases`/`closedOutParams`/`ptrIrefNames` provenance
    * sets): the semantics decides at run time and gets stuck (a dynamic hole, counted in
    * `dynamicHoleRisk`) on anything else -- a null, a string cursor, a struct or array object.
    * Excluded on purpose: a struct/union/class pointee (`*p = s` is an aggregate copy, not a
    * cell write), `void*`, unresolved types (`ANY`), and array-shaped pointees. */
  /** The pointer type of `n`, looking through `p + i` / `p - i` / `i + p`, whose own recorded
    * type is often `ANY` even though an operand is a typed pointer. */
  def pointerExprType(n: AstNode): String = {
    val t = staticTypeOf(n)
    if (isPointerType(t)) t
    else n match {
      case c: Call if c.methodFullName == "<operator>.addition" || c.methodFullName == "<operator>.subtraction" =>
        kidsOf(c).map(pointerExprType).find(isPointerType).getOrElse(t)
      case _ => t
    }
  }

  def genericScalarPointer(n: AstNode): Boolean = {
    val ty = pointerExprType(n)
    isPointerType(ty) && {
      val pointee = bareType(ty).dropRight(1)
      pointee.nonEmpty && pointee != "void" && pointee != "ANY" && !pointee.contains("[") &&
        !isClassType(pointee) && sizeofBytes(pointee).isDefined
    }
  }

  /** `011-reach-80pct-structural-rework` US1: `recv[idx]` where `recv` is a POINTER-typed value
    * (never an array-typed one: an unboxed array is a list value with its own `index`/`setIndex`
    * semantics) and the element is a scalar or pointer. Translated as `*(recv + idx)` through the
    * run-time pointer dispatch (`irefIndex` then `derefIref`/`setDerefIref`), which is stuck, never
    * wrong, when `recv` is not an interior pointer (a string cursor, a null, a struct object). */
  def genericPointerIndex(recv: AstNode): Boolean = {
    val ty = pointerExprType(recv)
    isPointerType(ty) && {
      val elem = bareType(ty).dropRight(1)
      elem.nonEmpty && elem != "void" && elem != "ANY" && !elem.contains("[") &&
        !isClassType(elem) && sizeofBytes(elem).isDefined
    }
  }

  /** Do pointer types `from` and `to` name scalar pointees of DIFFERENT byte sizes? False whenever
    * either side is untyped (`void`, unresolved) or not a scalar, since those give no size to compare. */
  def reinterpretsScalarPointee(from: String, to: String): Boolean = {
    def scalarSize(t: String): Option[Int] = {
      val bt = bareType(t)
      if (!isPointerType(bt)) None else { val pt = bt.dropRight(1); if (pt == "void" || pt.contains("[")) None else scalarSizeofBytes(pt) }
    }
    // A struct/class pointee on one side and a scalar (byte) pointee on the other is the classic
    // `(u8*)pObj + n` reinterpretation: the struct pointer is an object reference, the byte pointer
    // would step by BYTES into it.
    def classPointee(t: String): Boolean = {
      val bt = bareType(t); isPointerType(bt) && { val pt = bt.dropRight(1); pt != "void" && isClassType(pt) }
    }
    (scalarSize(from), scalarSize(to)) match {
      case (Some(a), Some(b)) => a != b
      case (Some(_), None)    => classPointee(to)
      case (None, Some(_))    => classPointee(from)
      case _                  => false
    }
  }



  /** `009-reduce-remaining-holes-4` US4: the resolvable aggregate name behind
    * `ty` when `ty` is EITHER an object type directly OR a POINTER to one --
    * `isClassType` deliberately excludes pointers (`&obj` needs the DISTINCTION
    * to decide identity-vs-location-model elsewhere in this file), but a field-
    * access RECEIVER'S own aggregate-ness is a different question: `p->f` and
    * `x.f` are the SAME operation once the receiver's VALUE is already a
    * `Val.ref` -- which a struct POINTER already is, by this file's own
    * established "object identity" convention (`&obj` where `obj` has class
    * type is the identity -- `Val.ref` is already a heap address), no less than
    * a boxed VALUE-typed local is. Confirmed live this session to matter:
    * `closedIrefOutParam`'s own `asField` check required `isClassType(ty)` on
    * the receiver's RAW type, which is FALSE for `BtCursor *pCur` (a pointer)
    * -- meaning the far MORE common C idiom (`p->field`, a pointer receiver)
    * was silently never eligible at all, only the rarer `s.field` (a value-
    * typed struct receiver) ever passed. */
  def fieldReceiverAggregateType(ty: String): Option[String] = {
    val b = bareType(ty)
    if (isClassType(ty)) Some(b)
    else if (b.endsWith("*") && isClassType(b.dropRight(1))) Some(b.dropRight(1))
    // `010-reach-90pct-hole-free`: a struct declared with an explicit TAG NAME
    // but lexically NESTED inside another struct's own body (`struct FKey {
    // ...; struct sColMap {...} aCol[1]; ...};`) is invisible to
    // `isClassType`/`aggregateNames` entirely -- both are keyed off Joern's
    // member/method-bearing `TypeDecl` set, and a nested tag's OWN bare-name
    // entry is an always-EMPTY stub (`structTypeDeclOfAny`'s own doc comment
    // has the full evidence: confirmed live, `sColMap` on its own reports
    // zero members and 7 characters of code, while the real, two-member body
    // lives under the QUALIFIED name `FKey.sColMap`). A qualified declaration
    // existing for this exact name AT ALL is itself sufficient proof the name
    // genuinely is a struct tag, regardless of whether ITS OWN member list
    // happens to be populated -- `structTypeDeclOfAny`'s own matching case,
    // consulted by every caller of THIS function, is what actually reads the
    // real content back out via `fieldTypeHasPointerFromText`'s text-based
    // fallback once this returns `Some`. */
    else if (typeDeclsByName.keys.exists(_.endsWith("." + b))) Some(b)
    else None
  }

  // ---- `006-reduce-remaining-holes`, Story 4: struct/union `sizeof` ----------

  /** Every `TypeDecl` of the program, by its bare (tag-stripped) name -- `cpg.typeDecl`
    * itself, not `aggregateNames`, because layout resolution needs the member LIST,
    * not merely a name to test membership against.
    *
    * `007-reduce-remaining-holes-2`: grouped by `stripDuplicateSuffix`'d name, for the
    * exact same reason `memberTypes` needs it (that doc comment has the full
    * explanation) -- without this, a struct's real, member-bearing `TypeDecl`
    * (`Foo<duplicate>0`) groups SEPARATELY from the plain-named, member-empty one
    * (`Foo`) that every use site's own type string actually resolves to, so
    * `.find(_.member.nonEmpty)` below never sees it. */
  lazy val typeDeclsByName: Map[String, List[TypeDecl]] =
    cpg.typeDecl.l.groupBy(td => stripDuplicateSuffix(bareType(td.fullName)))

  /** The `TypeDecl` actually carrying `ty`'s members, if this program has one --
    * `.find(_.member.nonEmpty)` skips a forward-only declaration in favour of the
    * real definition, mirroring `structTypeDeclOf`'s own callers' need for a member
    * LIST, not merely a name.
    *
    * `009-reduce-remaining-holes-4` US4: chases `typeAliases` -- the SAME table
    * `resolveIntType` already walks for scalar typedefs -- when the direct name has
    * no member-bearing `TypeDecl` of its own. Confirmed live: SQLite's `Mem` (its
    * core value struct) is `typedef struct sqlite3_value Mem;` -- Joern records
    * `Mem` itself as a 0-member typedef entry, with the real 10-member struct filed
    * under `sqlite3_value`, and `typeAliases` already has `Mem -> sqlite3_value`
    * from being built for exactly this purpose. The loop mirrors `resolveIntType`'s
    * own bounded-by-`seen` structure exactly (a self-referential alias exists in
    * this table already, per that function's own doc comment) -- reused, not
    * duplicated, per FR-003. */
  def structTypeDeclOf(ty: String): Option[TypeDecl] = {
    var t      = bareType(ty)
    var seen   = Set.empty[String]
    var result = Option.empty[TypeDecl]
    var go     = true
    while (go) {
      typeDeclsByName.get(t).flatMap(_.find(td => td.member.nonEmpty && !isEnumDecl(td))) match {
        case found @ Some(_) => result = found; go = false
        case None =>
          if (seen.contains(t) || isPointerType(t) || t.contains("(")) go = false
          else {
            seen += t
            typeAliases.get(t) match {
              case Some(n) => t = n
              case None    => go = false
            }
          }
      }
    }
    result
  }

  /** Recover only complete, plain integer-field declarations from a LOCAL's
    * own CPG source span. No layout is inferred. Bitfields, unions, attributes,
    * nested declarations, pointers, arrays and ambiguous declarators refuse. */
  def inlineIntegerStruct(l: Local): Option[List[(String, String)]] = {
    val declaration = """(?s)^\s*struct(?:\s+[A-Za-z_]\w*)?\s*\{([^{}]*)\}\s*([A-Za-z_]\w*)\s*$""".r
    val field = """^((?:(?:unsigned|signed)\s+)?(?:char|short(?:\s+int)?|int|long(?:\s+long)?(?:\s+int)?))\s+([A-Za-z_]\w*)$""".r
    l.code match {
      case declaration(body, name) if name == l.name && body.trim.endsWith(";") =>
        val fields = body.split(";", -1).toList.dropRight(1).map(_.trim).map {
          case field(ty, nm) if resolveIntType(ty).nonEmpty => Some(nm -> ty)
          case _ => None
        }
        val resolved = fields.flatten
        if (resolved.nonEmpty && resolved.size == fields.size &&
            resolved.map(_._1).distinct.size == resolved.size) Some(resolved)
        else None
      case _ => None
    }
  }

  /** `009-reduce-remaining-holes-4`: `structTypeDeclOf`'s own alias-chase, but
    * falling back to ANY `TypeDecl` under the resolved name -- including one
    * with an EMPTY member list -- when no variant has one. Deliberately a
    * SEPARATE function, not a change to `structTypeDeclOf` itself: that
    * function's own `.find(_.member.nonEmpty)` gate is load-bearing for ITS
    * other callers (`boxedStructs`'s own candidate computation, in particular,
    * reads `td.member.l.map(_.name)` directly -- returning an EMPTY-MEMBER
    * `TypeDecl` there would register a struct-boxing candidate with a spuriously
    * empty field list, a real regression risk, not a hypothetical one). This
    * one exists purely so `aggregateSizeofBytes` can hand a same-named,
    * zero-member `TypeDecl` to `structFieldSizesFromText`'s text-based fallback
    * -- confirmed live to matter: `os_unix.c`'s own `struct unix_syscall`
    * reports ZERO members under every name variant Joern gives it, so
    * `structTypeDeclOf` itself would never hand back a `TypeDecl` for it at
    * all, text-fallback or not. */
  /** `010-reach-90pct-hole-free`: a struct declared with an explicit TAG NAME
    * but LEXICALLY NESTED inside another struct's own body (`struct FKey {
    * ...; struct sColMap { int iFrom; char *zCol; } aCol[1]; ...};`) --
    * Joern qualifies that inner declaration's OWN `fullName` with the
    * ENCLOSING struct's name as a prefix (`FKey.sColMap`), but nothing about
    * `aCol`'s own declared TYPE (what every caller here actually looks `ty`
    * up BY) carries that prefix at all -- a bare-name lookup for `sColMap`
    * alone only ever finds an UNRELATED, always-empty stub `TypeDecl` Joern
    * also creates under that same bare name (confirmed live: `sColMap` on
    * its own reports zero members and 7 characters of `code`, while
    * `FKey.sColMap` reports the real two-member body), never the real
    * declaration, regardless of how many times the bare-name lookup is
    * retried. Searched for ONLY when the ordinary bare lookup found nothing
    * with real members -- this can only ADD capability, never take away an
    * existing correct resolution, since it is consulted strictly after
    * `structTypeDeclOf`'s own member-bearing search already came up empty.
    *
    * Deliberately NOT `.find(_.member.nonEmpty)` on this qualified branch,
    * unlike `structTypeDeclOf`'s own bare-name search above: confirmed live,
    * `FKey.sColMap` ITSELF reports zero structural members despite having
    * the real two-member body in its `.code` text (Joern's C frontend simply
    * never populates `member` for a struct declared inline as a field's own
    * type, only its bare, unrelated stub twin does NOT have the real code
    * either -- so requiring non-emptiness here would reject the one and only
    * `TypeDecl` that ever carries this shape's real content, defeating the
    * whole point of searching for it). Safe to take unconditionally because
    * the qualified-suffix match is already scoped tightly enough (exactly
    * one enclosing-struct-qualified name can end in `"." + bt`) that no
    * unrelated `TypeDecl` competes for it. `fieldTypeHasPointerFromText`'s
    * own text-based `.code` reading is what actually recovers the real
    * member types from here -- it never needed the structural member list. */
  def structTypeDeclOfAny(ty: String): Option[TypeDecl] = {
    val bt = bareType(ty)
    structTypeDeclOf(ty)
      .orElse(typeDeclsByName.keys.find(_.endsWith("." + bt))
        .flatMap(typeDeclsByName.get).flatMap(_.headOption))
      .orElse(typeDeclsByName.get(bt).flatMap(_.headOption))
  }

  /** `009-reduce-remaining-holes-4`: the field NAMES of a top-level struct/union
    * declaration, IN ORDER -- needed to positionally match a C aggregate
    * initializer's (`<operator>.arrayInitializer`) children back to the field
    * they populate. Exists because `TypeDecl.member` is unreliable for a
    * function-pointer-heavy struct: confirmed live, `sqlite3_module` has 27
    * real fields in `sqlite3.h`, but the CPG's own structural data reports
    * exactly one (`iVersion`). Reads the real file text
    * (`typeDeclSourceWindow`, the same truncation workaround
    * `aggregateSizeofBytes`/`hasPackingAttribute` already rely on), extracts
    * the body between the FIRST top-level `{` and its balanced `}`, and reads
    * one field name per `;`-terminated segment -- either a function-pointer
    * declarator's own `(*NAME)` group, or a plain trailing identifier before
    * an optional `[...]`. A struct containing a NESTED brace (an anonymous
    * union/struct member) has that block's own content stripped first
    * (`stripNestedBraces`, just below) so the nested member still counts as
    * exactly one correctly-positioned field, without this scheme trying (and
    * failing) to read INSIDE it. A multi-declarator line (`int a, b;`) or a
    * bitfield is still never matched -- neither can be safely read by this
    * scheme -- and any single segment this cannot cleanly read a name from
    * bails the WHOLE struct to `None`: a member order this cannot prove
    * correct must never silently mis-align a later field. */
  /** `009-reduce-remaining-holes-4`: a TypeDecl's own top-level `{...}` body
    * text, real-file-sourced (`typeDeclSourceWindow`) and found by genuine
    * brace-depth tracking rather than regex backtracking -- the shared first
    * step `structFieldOrder` and `anonymousNestedAggregates` both need, so
    * a struct's own boundary is computed (and cached) exactly once no matter
    * how many different things are read out of it. `None` when the window
    * has no `{` at all, or its braces never balance within the window --
    * both stay exactly the `None` either caller already returns for those
    * cases. */
  lazy val structBodyTextCache = scala.collection.mutable.Map.empty[String, Option[String]]
  def structBodyText(td: TypeDecl): Option[String] =
    structBodyTextCache.getOrElseUpdate(td.fullName, {
      val text = typeDeclSourceWindow(td)
      val braceOpen = text.indexOf('{')
      if (braceOpen < 0) None
      else {
        var depth = 0
        var i = braceOpen
        var closeIdx = -1
        while (i < text.length && closeIdx < 0) {
          text.charAt(i) match {
            case '{' => depth += 1
            case '}' => depth -= 1; if (depth == 0) closeIdx = i
            case _   =>
          }
          i += 1
        }
        if (closeIdx < 0) None else Some(text.substring(braceOpen + 1, closeIdx))
      }
    })

  /** `010-reach-90pct-hole-free` US2/US4: collapses every balanced `{...}` block
    * in `s` to nothing, leaving the surrounding declarator text intact -- e.g.
    * `union MemValue { double r; i64 i; ...; } u;` becomes `union MemValue  u;`.
    * Depth-tracked (mirrors `structBodyText`'s own boundary-finding scan just
    * above), not a single-level regex, so a doubly-nested anonymous
    * struct-in-union still collapses correctly rather than leaving a stray `}`
    * that would corrupt every segment after it.
    *
    * Exists because `structFieldOrder`/`fieldTypeHasPointerFromText` below used
    * to bail their ENTIRE struct to `None` the moment its body contained ANY
    * `{` at all -- correct for a struct genuinely too irregular to segment
    * safely (a nested brace's own `;`s would misalign the naive split), but far
    * too conservative for SQLite's own extremely common "anonymous union
    * member holds several typed alternatives" idiom (confirmed live:
    * `sqlite3_value`/`Mem`'s own `union MemValue { ... } u;`), where the field
    * this file actually needs -- `z`, `sqlite3_value`'s OWN top-level string
    * pointer -- sits OUTSIDE the union entirely and was never really
    * ambiguous. Stripping the nested block's CONTENT (not just skipping the
    * bail) keeps the surrounding semicolon boundaries correctly aligned: `u`
    * itself is still read as exactly one field, at its correct position,
    * simply with its own interior members left unresolved (honestly still
    * `None` if asked about, never guessed) -- a strict improvement, not a
    * weaker check, since nothing previously resolvable becomes unresolvable. */
  def stripNestedBraces(s: String): String = {
    val sb = new StringBuilder
    var depth = 0
    for (ch <- s) {
      if (ch == '{') depth += 1
      else if (ch == '}') { if (depth > 0) depth -= 1 }
      else if (depth == 0) sb.append(ch)
    }
    sb.toString
  }

  lazy val structFieldOrderCache = scala.collection.mutable.Map.empty[String, Option[List[String]]]
  def structFieldOrder(td: TypeDecl): Option[List[String]] =
    structFieldOrderCache.getOrElseUpdate(td.fullName, {
      structBodyText(td) match {
        case None => None
        case Some(rawBody) =>
          val body = stripNestedBraces(rawBody)
          val cleaned = body.replaceAll("/\\*(?s:.*?)\\*/", "").replaceAll("//[^\n]*", "")
          val segments = cleaned.split(";").map(_.trim).filter(_.nonEmpty)
          val fnPtrName = """\(\s*\*\s*([A-Za-z_]\w*)\s*\)""".r
          val plainName = """^.*[\s\*]([A-Za-z_]\w*)(?:\s*\[[^\]]*\])?$""".r
          val names = segments.map { seg =>
            // A function-pointer field's own argument list is riddled with commas
            // (`int (*xCreate)(sqlite3*, void*, int, ...)`) -- those are not the
            // multi-declarator/bitfield shapes this must refuse, so the comma/colon
            // bail applies only to the plain-field fallback, never before trying the
            // function-pointer pattern first.
            fnPtrName.findFirstMatchIn(seg).map(_.group(1)).orElse {
              if (seg.contains(",") || seg.contains(":")) None
              else seg match { case plainName(nm) => Some(nm); case _ => None }
            }
          }
          if (names.nonEmpty && names.forall(_.isDefined)) Some(names.map(_.get).toList) else None
      }
    })

  /** Whether a NAMED field of a struct is declared with a `*` in front of it --
    * `char *z;`, `const void *pPayload;`, a function-pointer field
    * (`int (*xOpen)(...)`, always pointer-shaped by construction) -- read from the
    * SAME real, brace-balanced source text `structFieldOrder` already parses, not
    * `Member.typeFullName`.
    *
    * Exists because Joern's own member type resolution silently misses this for a
    * real, common shape: confirmed live, `Token.z`/`Column.zCnName`/`IdList_item.
    * zName` and 482 raw call sites like them corpus-wide report `Member.
    * typeFullName == "ANY"` for a field that is, in the actual struct definition,
    * plainly `const char *`. Every one of those 482 sites is a cast reinterpreting
    * an already-pointer-shaped field as a DIFFERENT pointer type
    * (`(void*)pColDef->z`, `(u8*)pPage1->aData`) -- a representation-preserving
    * no-op under Core's heap model exactly like any other pointer-to-pointer cast
    * (`castOperandIsPointerShaped`'s own doc comment has the full argument), but
    * `isPointerType("ANY")` answers `false` and the cast holes on a type gap, not
    * a real semantics gap.
    *
    * Answers `None` (not `false`) when the field cannot be found or the struct's
    * body cannot be safely segmented at all (a nested brace, `structFieldOrder`'s
    * own bail conditions) -- callers must treat that as "unproven," never as a
    * negative answer, so a struct this scheme cannot read never gets miscounted as
    * "confirmed not a pointer." */
  /** The field-scanning core of `fieldTypeHasPointerFromText`, factored out so
    * `castFieldOperandPointerShaped`'s own two-hop case (just below) can run the
    * IDENTICAL segment scan against a nested anonymous union/struct's own inner
    * body text (`anonymousNestedAggregates`'s own `innerBodyText`) rather than a
    * whole `TypeDecl`'s -- there is no `TypeDecl` for an anonymous member to
    * pass in at all (confirmed live: Joern gives an anonymous union MEMBER's own
    * `typeFullName` as the bare, non-identifying string `"union"`, and creates no
    * separate `TypeDecl` anywhere carrying its real member list), so the text
    * this scans has to come from the SOURCE, already-extracted-by-brace-matching
    * inner body instead. */
  def fieldTypeIsPointerInBodyText(rawBody: String, field: String): Option[Boolean] = {
    val body = stripNestedBraces(rawBody)
    val cleaned = body.replaceAll("/\\*(?s:.*?)\\*/", "").replaceAll("//[^\n]*", "")
    val segments = cleaned.split(";").map(_.trim).filter(_.nonEmpty)
    val fnPtrName = """\(\s*\*\s*([A-Za-z_]\w*)\s*\)""".r
    val plainName = """^.*[\s\*]([A-Za-z_]\w*)(?:\s*\[[^\]]*\])?$""".r
    segments.collectFirst {
      case seg if fnPtrName.findFirstMatchIn(seg).exists(_.group(1) == field) => true
      case seg if !seg.contains(",") && !seg.contains(":") &&
                  (seg match { case plainName(nm) => nm == field; case _ => false }) =>
        // `010-reach-90pct-hole-free`: an ARRAY-declared field (`u8 out[64];`) is
        // pointer-shaped too -- C decays an array lvalue to a pointer to its first
        // element in exactly the context this predicate exists for (a cast operand,
        // `(void*)sqlite3Prng.out`) -- `isPointerType` itself already treats a `[...]`
        // type string this way (confirmed: its own `.matches(".*\\[.*\\]")` arm), so
        // this text-based fallback was inconsistent with it, checking only for `*`
        // and silently missing every array field. `seg`'s own trailing `]` is
        // sufficient evidence on its own: `plainName`'s match above already required
        // the field name to be followed by nothing but an optional `[...]`, so a
        // segment ending in `]` at this point can only be this field's own array
        // dimension, never a later field or an unrelated bracket.
        seg.contains("*") || seg.endsWith("]")
    }
  }

  def fieldTypeHasPointerFromText(td: TypeDecl, field: String): Option[Boolean] =
    structBodyText(td).flatMap(fieldTypeIsPointerInBodyText(_, field))

  /** A bitfield member (research.md §4): `typeFullName` alone stays the plain base
    * type (`int x : 3` has `typeFullName=int`), so the width survives only in the
    * member's own surface text -- the same "read `.code` when the type alone does
    * not carry the fact" pattern `castTargetIsPointer` already established. No
    * attempt is made to sum bitfield widths into a byte count: C's own bit-to-byte
    * packing for adjacent bitfields is itself platform/ABI-defined, and this
    * project has no existing model for it. */
  val bitfieldSuffix = """:\s*\d+\s*$""".r
  def isBitfieldMember(m: Member): Boolean = bitfieldSuffix.findFirstIn(m.code).isDefined

  /** A struct-level packing/alignment attribute, visible verbatim on the
    * declaration's own source text (research.md §4). Disqualifies the whole
    * struct unconditionally -- not narrowed to specifically `packed`/`aligned`,
    * the same conservative-by-construction choice `005`'s own
    * `modelDependentNames` gate already made, because distinguishing a
    * layout-affecting attribute from an unrelated one (`__attribute__
    * ((deprecated))`) would need a hardcoded allowlist that could misclassify
    * an attribute never tested against a live corpus.
    *
    * `009-reduce-remaining-holes-4` US4: reads `typeDeclSourceWindow(td)` (the
    * REAL, untruncated source), not `td.code` directly -- confirmed live this
    * session that `TypeDecl.code` is silently capped by Joern at 1000
    * characters, and a packing attribute trailing a LARGE struct declaration
    * (`} __attribute__((packed));`) could fall past that cutoff. Getting this
    * SPECIFIC check wrong is not merely a missed hole the way the sizing gap
    * this same truncation caused elsewhere was: a packed struct wrongly
    * classified as unpacked would let `aggregateSizeofBytes` compute a size
    * using ordinary (wrong) alignment rules and return it as if resolved --
    * silently wrong, not honestly holed, exactly the failure mode Constitution
    * Principle III exists to prevent. Fixed alongside the sizing gap rather
    * than left as a latent risk once the same root cause was found. */
  def hasPackingAttribute(td: TypeDecl): Boolean = {
    val src = typeDeclSourceWindow(td)
    src.contains("__attribute__") || src.contains("#pragma pack")
  }

  /** A member's own size: `sizeofBytes` for a scalar/pointer/array-of-scalar member,
    * recursing into `aggregateSizeofBytes` below for a member that is itself an
    * aggregate (research.md §4's scope correction -- resolved HERE, statically,
    * not deferred to Story 5's runtime heap model), and recursing through
    * `sizeofBytes`'s own `arrayShape` one dimension at a time for an array of
    * aggregates.
    *
    * A flexible array member is checked EXPLICITLY, first, rather than trusted to
    * fall through: research.md §4 assumed `char[]` (a flexible array member's own
    * `typeFullName`, confirmed live) already reaches `None` via `sizeofBytes`'s
    * `arrayShape` regex requiring a digit, PLUS `isPointerType` rejecting it too --
    * checked directly against a live fixture during implementation (not merely
    * re-trusted from the citation) and found WRONG for the second half:
    * `isPointerType`'s own `.*\[.*\]` regex matches EMPTY brackets as readily as
    * a sized array, so `char[]` silently fell through to the POINTER width (8),
    * not `None` -- exactly the "well-typed, hole-free, silently wrong" failure
    * mode this whole project exists to catch, caught here before it shipped. */
  /** Cross-session bug report, `009-reduce-remaining-holes-4`: a live cycle-guard
    * for `aggregateSizeofBytes`, tracking which `TypeDecl`s are currently ON THE
    * STACK of an in-progress size computation. `aggregateSizeofBytes` ->
    * `structFieldSizesFromText` -> `segmentSizes` -> `memberSizeofBytes` ->
    * `aggregateSizeofBytes` is a real recursive chain, and none of it is
    * memoized against RE-ENTRANCY the way `structBodyTextCache`/
    * `structFieldOrderCache` cache their OWN, non-recursive results. A struct
    * cannot genuinely contain itself by value in valid C, so a real cycle here
    * is always a MISRESOLUTION (a duplicate-`TypeDecl` variant, or a text-parsed
    * member-type string that happens to read back to a type already being
    * sized higher up the same call stack) -- not reproduced against this
    * session's own `src/`-only bounded corpus, but reported from a separate
    * session's run of this notebook's own full, UNBOUNDED corpus (`ext/`/
    * `test/`/`tool/` included, a materially larger surface this session's local
    * sandbox has never parsed) as a real `StackOverflowError` crashing the whole
    * transpiler run. Falling back to `None` (the existing `op:sizeOf:object`
    * hole) the moment a cycle is detected is strictly safer than crashing --
    * exactly the "hole, not a guess, and never a crash" standard every other
    * fallback in this file already holds itself to -- and costs nothing for the
    * overwhelming non-cyclic case: the guard is released the moment each type's
    * OWN computation finishes, so an unrelated LATER request for the same type
    * (not nested inside a live cycle) still resolves normally.
    *
    * Declared HERE, before `memberSizeofBytes` rather than immediately above
    * `aggregateSizeofBytes` itself, for the same script-level forward-reference
    * reason `isNullLiteral`'s own doc comment explains: `memberSizeofBytes`
    * (just below) already forward-references `aggregateSizeofBytes`, and this
    * `val` sitting between the two would otherwise block that. */
  val sizeofInProgress = scala.collection.mutable.Set.empty[String]

  // `010-reach-90pct-hole-free`: no longer gated behind `isClassType(ty)` --
  // that coarse pre-check has real false negatives of its own (`unix_syscall`
  // reports zero members under EVERY name variant Joern gives it, so neither
  // of `isClassType`'s own two proof routes -- a member-bearing `TypeDecl`, or
  // `fieldOwnerTypes`'s field-access evidence -- ever fires for it, even
  // though `aggregateSizeofBytes` can size it just fine via source text once
  // actually asked to try). `aggregateSizeofBytes` has its OWN, stronger
  // internal gate (`structTypeDeclOfAny` must find a real `TypeDecl`, and
  // `structBodyText` must find a real `{...}` body to parse) -- safe to call
  // unconditionally and let IT decide, rather than pre-filtering with a
  // cruder check that can say no when the real answer is yes.
  def memberSizeofBytes(ty: String): Option[Int] = bareType(ty) match {
    case t if t.endsWith("[]")  => None
    case arrayShape(elem, n)    => memberSizeofBytes(elem).map(_ * n.toInt)
    case _ => sizeofBytes(ty).orElse(aggregateSizeofBytes(ty))
  }

  /** `006-reduce-remaining-holes`, Story 4 (FR-009/FR-010): the byte size of a
    * struct or union whose full layout is resolvable -- standard C aggregate
    * layout, each member placed at the next offset that is a multiple of its own
    * alignment (alignment == the member's own resolved size, consistent with this
    * project's existing scalar-sizing convention), a union's members instead all
    * overlapping at offset zero, and the whole aggregate's size rounded up to its
    * own alignment (the max of its members'). `None` -- stays the existing
    * `op:sizeOf:object` hole, unrelabelled, exactly as today -- when the struct
    * itself carries a packing attribute, has no member list this program can see,
    * or any one member is a bitfield or has its own unresolvable size. */
  /** `009-reduce-remaining-holes-4` US4: Joern's C frontend never records a
    * member list for an ANONYMOUS nested union/struct member -- confirmed live,
    * this session, by direct query against every name variant reachable
    * (`unionMemValue`, the qualified `sqlite3_value.MemValue`, ...): every one
    * has zero members, under any name. What it DOES carry is the outer
    * aggregate's own `.code`, the real, verbatim source text of the whole
    * declaration -- confirmed to include the nested block's own member lines,
    * not just the outer members (checked directly against `sqlite3_value`'s own
    * `union MemValue { double r; i64 i; ...  } u;`). This is a genuinely NEW
    * mechanism (source-text parsing), not a same-tier reuse of `resolveIntType`/
    * `structTypeDeclOf`/etc -- deliberately conservative in exchange: every
    * member line in the nested block must match a single, simple `TYPE NAME;`
    * declarator with no comma, bracket, paren, colon, or brace of its own
    * (multi-declarator, array, function-pointer, bitfield, and doubly-nested
    * shapes all bail to `None` rather than being misparsed) -- a member this
    * cannot classify correctly must stay an honest hole, never a guessed byte
    * count (Constitution Principle III). Regex backtracking (not manual brace
    * counting) finds the correct CLOSING brace even when the block's own
    * members happen to contain braces themselves, because the pattern requires
    * the member NAME to immediately follow it -- but the explicit no-brace check
    * on every extracted segment below is what actually protects against a
    * doubly-nested block's own inner members being silently absorbed, since
    * those inner lines would otherwise still individually look like valid
    * (wrong) `TYPE NAME;` declarators. */
  /** `009-reduce-remaining-holes-4` US4 (dominance-push follow-on): an ARRAY-
    * shaped member of the nested block, `TYPE NAME[SIZE_EXPR];` -- confirmed
    * live to be the DOMINANT real shape once the plain-scalar case above was
    * fixed (`Bitvec`/`Table`/`Walker`'s own anonymous unions all hold a
    * fixed-size array in every arm: `BITVEC_TELEM aBitmap[BITVEC_NELEM];`,
    * `Bitvec *apSub[BITVEC_NPTR];`, ...). `SIZE_EXPR` is resolved via
    * `resolveMacroArraySize` -- the SAME macro-size table this file already
    * builds for exactly this purpose (`boxedArrays`'s own local-array sizing)
    * -- reused here, not duplicated, exactly as `resolveIntType`/
    * `structTypeDeclOf`'s own alias-chase was reused rather than rebuilt
    * earlier this session. A size expression that table cannot resolve (a
    * `sizeof`, a multi-term expression, an unlisted macro) yields `None` for
    * this ONE member, which -- per `sizes.forall(_.isDefined)` below --
    * conservatively fails the WHOLE nested block rather than silently
    * skipping just that member. */
  lazy val nestedArrayDeclLine = """^(.*[\s\*])([A-Za-z_]\w*)\[([^\[\]]*)\]$""".r

  /** `009-reduce-remaining-holes-4`: EVERY top-level anonymous union/struct
    * member of `td`'s own body, found in ONE linear brace-depth-tracked scan
    * over `structBodyText(td)` -- `memberName -> (isUnion, innerBodyText)`.
    * Supersedes the original per-member-name approach (a fresh regex search
    * for `"union {...} " + memberName + ";"` against the whole 300-line
    * `typeDeclSourceWindow`, re-run once per member), which had two real
    * gaps this fixes: it re-anchored at the START of the window every time,
    * so it silently found only the FIRST anonymous aggregate in a struct
    * with more than one -- confirmed live, `Expr`'s own `u`/`x`/`w`/`y`
    * (four separate anonymous unions): only `u`, the first, ever resolved,
    * because the lazy `(.*?)` searching for `x`'s own closing `} x;` had no
    * way to stop at `u`'s closing `} u;` first and so swallowed `u`'s entire
    * block into what it thought was `x`'s body -- caught the SAME safe way
    * every other misparse here is, the swallowed content's own embedded `{`
    * failing a segment's no-brace check and correctly bailing `x` to `None`
    * rather than computing a wrong size, but at the cost of `x`/`w`/`y`
    * never resolving at all. And unbounded reuse of the whole 300-line
    * window (rather than `td`'s own `{...}` span alone) risked reading a
    * LATER, unrelated declaration's own same-named block by coincidence --
    * this scan stays inside `structBodyText(td)`, which is already bounded
    * to this one struct by real brace matching, so neither gap can recur.
    * A block whose close is not immediately followed by `IDENT;` (a nested
    * aggregate that is itself typedef'd, or any other shape this does not
    * recognise) is simply not recorded and scanning continues past it --
    * not a failure, the same "not the shape we handle" non-match every
    * other lookup here already treats as absence, not error. */
  lazy val anonymousNestedAggregatesCache = scala.collection.mutable.Map.empty[String, Map[String, (Boolean, String)]]
  def anonymousNestedAggregates(td: TypeDecl): Map[String, (Boolean, String)] =
    anonymousNestedAggregatesCache.getOrElseUpdate(td.fullName, {
      structBodyText(td) match {
        case None => Map.empty
        case Some(body) =>
          val kwPat  = """\b(union|struct)\s*(?:[A-Za-z_]\w*\s*)?\{""".r
          val nameAt = """^\s*([A-Za-z_]\w*)\s*;""".r
          var result = Map.empty[String, (Boolean, String)]
          var pos    = 0
          var stop   = false
          while (!stop) {
            kwPat.findFirstMatchIn(body.substring(pos)) match {
              case None => stop = true
              case Some(m) =>
                val kw      = m.group(1)
                val absOpen = pos + m.end - 1
                var depth = 0
                var i = absOpen
                var closeIdx = -1
                while (i < body.length && closeIdx < 0) {
                  body.charAt(i) match {
                    case '{' => depth += 1
                    case '}' => depth -= 1; if (depth == 0) closeIdx = i
                    case _   =>
                  }
                  i += 1
                }
                if (closeIdx < 0) stop = true
                else {
                  val innerBody = body.substring(absOpen + 1, closeIdx)
                  nameAt.findPrefixMatchOf(body.substring(closeIdx + 1)) match {
                    case Some(nm) =>
                      result += nm.group(1) -> (kw == "union", innerBody)
                      pos = closeIdx + 1 + nm.end
                    case None =>
                      pos = closeIdx + 1
                  }
                }
            }
          }
          result
      }
    })

  /** `castOperandIsPointerShaped`'s own check, extended to a field/index-access
    * operand whose FIELD's type Joern could not resolve but the real struct
    * source text (`fieldTypeHasPointerFromText`, just above) confirms is a
    * pointer -- see that function's own doc comment for why this case exists and
    * is sound. Kept as a SEPARATE function rather than folded into
    * `castOperandIsPointerShaped` itself: that def sits well before
    * `fieldReceiverAggregateType`/`structTypeDeclOfAny`/
    * `fieldTypeHasPointerFromText` in this file's own top-level body, and this
    * script's forward-reference rule (`isNullLiteral`'s own doc comment has the
    * full explanation) would reject the call from there.
    *
    * `010-reach-90pct-hole-free`: positioned HERE, after `anonymousNestedAggregates`
    * rather than at its original spot right after `fieldTypeHasPointerFromText`,
    * for the identical forward-reference reason -- the two-hop case just below
    * calls `anonymousNestedAggregates`, defined immediately above, and this
    * script's own forward-reference rule rejects a call crossing an
    * intervening `val` (confirmed by trying the original position first: it
    * failed with exactly the `arrayShape`-style error this file's other
    * comments already document). */
  def castFieldOperandPointerShaped(operand: AstNode): Boolean =
    asField(operand).exists { case (recv, field) =>
      fieldReceiverAggregateType(staticTypeOf(recv))
        .flatMap(structTypeDeclOfAny)
        .flatMap(fieldTypeHasPointerFromText(_, field))
        .getOrElse(false) ||
      // `010-reach-90pct-hole-free`: the SECOND-hop of a chain through an
      // anonymous union/struct member -- `pExpr->u.zToken`, where `u` is
      // `union { char *zToken; int iValue; } u;` declared inline inside
      // `Expr`'s own body with no tag name at all. `recv` here is itself a
      // field access (`pExpr->u`), and `staticTypeOf(recv)` resolves (via
      // `memberTypes`) to the bare, non-identifying string Joern gives EVERY
      // anonymous union member's own `typeFullName`: literally `"union"`
      // (confirmed live), which is not merely unresolved but actively
      // MISLEADING -- `fieldReceiverAggregateType`/`structTypeDeclOfAny`
      // above already can't do anything useful with it, since no `TypeDecl`
      // anywhere carries "union"'s own member list (there IS no such type;
      // "union" is not a name, it's Joern's placeholder for "anonymous").
      // The real member list already has a home: `anonymousNestedAggregates`
      // (built for the SIZING side of this exact idiom, `009`) reads it
      // straight from `Expr`'s own source text by brace-matching, keyed by
      // the OUTER field name (`u`) off the ENCLOSING struct's `TypeDecl`
      // (`Expr`, found the ordinary way via `recv`'s OWN receiver, one hop
      // further up) -- so this asks for `recv`'s receiver's aggregate type,
      // not `recv`'s own (unusable) one.
      asField(recv).exists { case (recv2, outerField) =>
        fieldReceiverAggregateType(staticTypeOf(recv2))
          .flatMap(structTypeDeclOfAny)
          .flatMap(td => anonymousNestedAggregates(td).get(outerField))
          .flatMap { case (_, innerBody) => fieldTypeIsPointerInBodyText(innerBody, field) }
          .getOrElse(false)
      }
    }

  /** `010-reach-90pct-hole-free`: the layout arithmetic `anonymousNestedAggregateSize`
    * already applies to ONE resolved nested aggregate's own member-size list --
    * factored out so `segmentSizes` below (a struct/union body) and this
    * function's own recursive call into a nested block use the exact same
    * offset/alignment rules, not two copies that could drift. */
  def aggregateLayoutBytes(memberSizes: List[Int], isUnion: Boolean): Int = {
    var offset   = 0
    var maxAlign = 1
    memberSizes.foreach { sz =>
      if (sz > maxAlign) maxAlign = sz
      if (!isUnion) { offset = ((offset + sz - 1) / sz) * sz; offset += sz }
    }
    val raw = if (isUnion) memberSizes.max else offset
    ((raw + maxAlign - 1) / maxAlign) * maxAlign
  }

  /** `009-reduce-remaining-holes-4`: the per-segment size-classification rules
    * `anonymousNestedAggregateMemberSizes` already established, factored out so
    * `structFieldSizesFromText` below can apply the SAME rules to a top-level
    * struct's own body instead of an inner nested aggregate's -- an array field
    * (`resolveMacroArraySize` on its bracket contents), a plain scalar/pointer
    * field (`memberSizeofBytes` on its type text -- this is what makes a
    * function-pointer TYPEDEF field resolve correctly here, via
    * `functionPointerTypedefNames`, without this function needing to know
    * anything about function pointers itself), or anything this cannot cleanly
    * read (a bitfield, a multi-declarator) bailing the WHOLE body to `None`
    * rather than silently skipping just that one segment.
    *
    * `010-reach-90pct-hole-free`: a nested `struct {...} name;`/`union {...}
    * name;` segment -- previously ALSO an automatic bail (any embedded `{`
    * failed every segment's own no-brace check) -- is now recognised and
    * RECURSED into, using the exact same brace-depth-tracked scan
    * `anonymousNestedAggregates` already uses to find a top-level struct's own
    * anonymous members, rather than the naive `.split(";")` this function used
    * before: a plain split cannot tell a nested block's OWN internal `;`s
    * apart from the segment boundaries between DIFFERENT top-level members, so
    * finding a nested aggregate at all requires walking the body once,
    * tracking brace depth, exactly as the sibling function does.
    *
    * Live-confirmed the DOMINANT reason `sizeof(Table)`/`sizeof(Expr)` (and
    * everywhere either is boxed/allocated by size, corpuswide -- both among
    * SQLite's most heavily-used core structs) still holed as `op:sizeOf:object`
    * despite `009`'s own anonymous-union work: `Table.u`'s own union holds a
    * nested `struct { ... } ` arm per table kind (ordinary/view/virtual),
    * and `Expr.y`'s union holds `Table *pTab; Window *pWin; int nReg; struct {
    * int iAddr; int regReturn; } sub;` -- a trailing nested struct arm after
    * three ordinary ones. Both unions' OTHER members were already individually
    * resolvable; the one nested-struct segment was enough to bail the WHOLE
    * union to `None` under the old any-brace-fails rule, taking the entire
    * struct's own sizeof down with it. Recursion is naturally bounded by the
    * SOURCE's own real nesting depth (never more than a couple of levels in
    * practice) -- no artificial round cap needed, unlike this file's other
    * bounded-fixed-point mechanisms, because each recursive call operates on a
    * texually SMALLER, disjoint substring (the nested block's own inner body),
    * not a graph that could cycle. */
  def segmentSizes(rawBody: String, filePath: String): Option[List[Int]] = {
    val body = rawBody.replaceAll("/\\*(?s:.*?)\\*/", "").replaceAll("//[^\n]*", "")
    val declLine   = """^(.*[\s\*])([A-Za-z_]\w*)$""".r
    val nestedKw   = """\A(union|struct)\s*(?:[A-Za-z_]\w*\s*)?\{""".r
    val nameAt     = """^\s*([A-Za-z_]\w*)\s*;""".r
    var pos    = 0
    var sizes  = List.empty[Int]
    var ok     = true
    var sawAny = false
    while (ok && pos < body.length) {
      while (pos < body.length && body.charAt(pos).isWhitespace) pos += 1
      if (pos < body.length) {
        nestedKw.findPrefixMatchOf(body.substring(pos)) match {
          case Some(kwM) =>
            val isUnion = kwM.group(1) == "union"
            val absOpen = pos + kwM.end - 1
            var depth = 0
            var i = absOpen
            var closeIdx = -1
            while (i < body.length && closeIdx < 0) {
              body.charAt(i) match {
                case '{' => depth += 1
                case '}' => depth -= 1; if (depth == 0) closeIdx = i
                case _   =>
              }
              i += 1
            }
            if (closeIdx < 0) ok = false
            else nameAt.findPrefixMatchOf(body.substring(closeIdx + 1)) match {
              case Some(nm) =>
                segmentSizes(body.substring(absOpen + 1, closeIdx), filePath) match {
                  case Some(innerSizes) if innerSizes.nonEmpty =>
                    sizes = sizes :+ aggregateLayoutBytes(innerSizes, isUnion)
                    sawAny = true
                    pos = closeIdx + 1 + nm.end
                  case _ => ok = false
                }
              case None => ok = false
            }
          case None =>
            val semiIdx = body.indexOf(';', pos)
            if (semiIdx < 0) { ok = false }
            else {
              val seg = body.substring(pos, semiIdx).trim
              pos = semiIdx + 1
              if (seg.nonEmpty) {
                sawAny = true
                val segSize = seg match {
                  case nestedArrayDeclLine(tyPart, _, sizeExpr) if !tyPart.exists(",(){}:".contains(_)) =>
                    val n =
                      if (sizeExpr.trim.matches("""\d+""")) Some(sizeExpr.trim.toInt)
                      else resolveMacroArraySize(sizeExpr, filePath)
                    n.flatMap(nn => memberSizeofBytes(tyPart.trim).map(_ * nn))
                  case _ if seg.exists(",[(){}:".contains(_)) => None
                  case declLine(tyPart, _) => memberSizeofBytes(tyPart.trim)
                  case _ => None
                }
                segSize match {
                  case Some(sz) => sizes = sizes :+ sz
                  case None     => ok = false
                }
              }
            }
        }
      }
    }
    if (ok && sawAny) Some(sizes) else None
  }

  def anonymousNestedAggregateMemberSizes(td: TypeDecl, memberName: String,
                                           isUnion: Boolean): Option[List[Int]] =
    anonymousNestedAggregates(td).get(memberName).filter(_._1 == isUnion)
      .flatMap { case (_, rawBody) => segmentSizes(rawBody, td.filename) }

  /** `009-reduce-remaining-holes-4`: when a top-level struct/union's OWN
    * `TypeDecl.member` list is completely empty -- confirmed live, `os_unix.c`'s
    * `struct unix_syscall { const char *zName; sqlite3_syscall_ptr pCurrent;
    * sqlite3_syscall_ptr pDefault; }` reports ZERO members under every name
    * variant Joern gives it (`unix_syscall`, the erroneous `staticunix_syscall`
    * `bareType` now also resolves, even the array-shaped `[]` sibling) -- this
    * is a strictly worse version of the SAME gap `structFieldOrder`/
    * `vtableFieldsOf` were already built to work around for a
    * function-pointer-heavy struct, not a new phenomenon. Applies `segmentSizes`
    * (the SAME per-segment rules `anonymousNestedAggregateMemberSizes` already
    * uses for an inner nested aggregate) to the struct's own top-level,
    * brace-matched body (`structBodyText`) instead. */
  def structFieldSizesFromText(td: TypeDecl): Option[List[Int]] =
    structBodyText(td).flatMap(body => segmentSizes(body, td.filename))

  /** `009-reduce-remaining-holes-4` US4: the byte size of an anonymous nested
    * union/struct member, via `anonymousNestedAggregateMemberSizes` above, using
    * the SAME layout arithmetic `aggregateSizeofBytes` already uses for a
    * normal, Joern-visible aggregate -- reused directly, not duplicated. */
  def anonymousNestedAggregateSize(td: TypeDecl, memberName: String, isUnion: Boolean): Option[Int] =
    anonymousNestedAggregateMemberSizes(td, memberName, isUnion)
      .filter(_.nonEmpty).map(aggregateLayoutBytes(_, isUnion))

  /** `010-reach-90pct-hole-free`: the byte size of `td`, via ITS OWN top-level
    * source text (`structFieldSizesFromText`), using the SAME layout
    * arithmetic (`aggregateLayoutBytes`) the structural, member-list-based
    * path uses -- a SEPARATE, INDEPENDENT computation `aggregateSizeofBytes`
    * (below) now falls back to whenever the structural path fails, not only
    * when `td.member.l` started out empty. Factored out so both callers
    * (the "no members at all" case and the NEW "some members resolved
    * structurally, one did not" case) share one implementation rather than
    * two copies of the same alignment/offset arithmetic. */
  def aggregateSizeofBytesViaText(td: TypeDecl): Option[Int] =
    structFieldSizesFromText(td).map(szs => aggregateLayoutBytes(szs, td.code.trim.startsWith("union")))

  /** `010-reach-90pct-hole-free`: the byte size of ONE ELEMENT of a LOCAL
    * variable declared with an inline, UNNAMED (no tag at all) struct/union
    * element type -- `static const struct { u8 i; u8 nChar; u8 code; }
    * aKeyword[] = {...};`, SQLite's own recurring local dispatch/keyword-
    * table idiom (`sqlite3JoinType`'s own `aKeyword`, and others sharing the
    * identical shape). Confirmed live: Joern's OWN `typeFullName` for such a
    * local is literally `"const[]"` (or similar) -- the anonymous element
    * type's identity is dropped entirely, keeping only the qualifier and the
    * empty array brackets -- while the REAL declaration survives completely
    * intact in the `Local` node's own `.code`. Applies the SAME text-based
    * technique `structFieldSizesFromText`/`segmentSizes` already use for a
    * real, tag-named struct's own top-level body, here to a LOCAL's inline
    * element type instead: extracts the first balanced `{...}` block from
    * the declaration text (brace-matched, not regex-backtracked, mirroring
    * `structBodyText`'s own established technique) and runs it through the
    * identical `segmentSizes`/`aggregateLayoutBytes` pipeline. `None` when
    * `localCode` has no `{` at all (an ordinary, non-anonymous-typed local --
    * the overwhelming majority -- never reaches this far in the first place,
    * see this function's own call site) or its braces never balance. */
  def anonymousLocalElementSizeofBytes(localCode: String, filePath: String): Option[Int] = {
    val braceOpen = localCode.indexOf('{')
    if (braceOpen < 0) None
    else {
      var depth = 0
      var i = braceOpen
      var closeIdx = -1
      while (i < localCode.length && closeIdx < 0) {
        localCode.charAt(i) match {
          case '{' => depth += 1
          case '}' => depth -= 1; if (depth == 0) closeIdx = i
          case _   =>
        }
        i += 1
      }
      if (closeIdx < 0) None
      else {
        val body = localCode.substring(braceOpen + 1, closeIdx)
        val isUnion = localCode.substring(0, braceOpen).contains("union")
        segmentSizes(body, filePath).filter(_.nonEmpty).map(aggregateLayoutBytes(_, isUnion))
      }
    }
  }

  /** `010-reach-90pct-hole-free`: `anonymousLocalElementSizeofBytes`'s own
    * call-site half -- given a `sizeof`'s OPERAND (`aKeyword[0]`, or a bare
    * `aKeyword` used as a single-element stand-in, though the latter is not
    * sampled live and not specifically targeted here), finds the base LOCAL
    * NAME, looks up ITS OWN declaration in the CURRENT method's `local.l`,
    * and sizes it via the text-based fallback above -- `None` immediately
    * (no attempt at all) unless the operand's own receiver is a bare
    * identifier, so this can never misfire on a shape it was not built for. */
  def anonymousLocalArrayElementSizeofBytes(operand: AstNode): Option[Int] =
    (asIndex(operand).flatMap { case (r, _) => rawLocalOrParamName(r) } orElse rawLocalOrParamName(operand))
      .flatMap { nm =>
        var n: AstNode = operand
        var go = true
        while (go) n match {
          case _: Method => go = false
          case other => scala.util.Try(other.astParent) match {
            case scala.util.Success(p) => n = p
            case scala.util.Failure(_) => go = false
          }
        }
        (n match { case meth: Method => Some(meth); case _ => None })
          .flatMap(_.local.l.find(_.name == nm))
      }
      .flatMap(l => anonymousLocalElementSizeofBytes(l.code, l.file.name.headOption.getOrElse("")))

  /** `010-reach-90pct-hole-free`: REWORKS how this whole function fails.
    * Before this push, the structural (member-list) path was ALL-OR-NOTHING:
    * one field whose OWN type `memberSizeofBytes` could not resolve --  a
    * bitfield, a nested aggregate the anonymous-member parser could not read,
    * a typedef chain this file has no entry for -- discarded the ENTIRE
    * struct's layout computation, throwing away every OTHER field's already-
    * successfully-resolved size along with it. Live-sampled directly against
    * this exact failure (not guessed at): `SrcItem`/`Column`/`Index`/
    * `WhereLoop` all measure `isClassType = true` (correctly recognized as
    * real, known aggregates) yet still hole on `op:sizeOf:object` -- the
    * TYPE classification was never the problem for these; `aggregateSizeofBytes`'s
    * own internal all-or-nothing collapse was.
    *
    * The fix is not a smarter per-field resolver (a genuinely open-ended
    * task with no natural stopping point); it is recognizing that this file
    * ALREADY has a SECOND, fully independent way to size a struct --
    * `structFieldSizesFromText`, which reads the SAME struct's real source
    * text directly rather than walking Joern's own (sometimes incomplete)
    * structural member list -- and using it as a FALLBACK for the structural
    * path's failure, not only for the narrower case (`members.isEmpty`) this
    * file already tried it for. The two methods fail for DIFFERENT reasons
    * (structural: a field's typeFullName resolves to something
    * `memberSizeofBytes` has no entry for; textual: the source text itself
    * cannot be safely segmented), so a struct only remaining unresolved after
    * BOTH have been tried is a substantially stronger claim than either
    * alone. */
  def aggregateSizeofBytes(ty: String): Option[Int] =
    structTypeDeclOfAny(ty).flatMap { td =>
      if (hasPackingAttribute(td) || !sizeofInProgress.add(td.fullName)) None
      else try {
        val members = td.member.l
        if (members.isEmpty) aggregateSizeofBytesViaText(td)
        else {
          val isUnion = td.code.trim.startsWith("union")
          var offset = 0
          var maxSize = 0
          var maxAlign = 1
          var ok = true
          members.foreach { m =>
            if (ok) {
              if (isBitfieldMember(m)) ok = false
              else {
                val direct = memberSizeofBytes(m.typeFullName)
                // `009-reduce-remaining-holes-4` US4: try BOTH keywords rather than
                // gating on `bareType(m.typeFullName) == "union"/"struct"` -- confirmed
                // live that Joern does not consistently spell an anonymous nested
                // aggregate's OWN typeFullName as the bare keyword; it sometimes
                // synthesizes a tag from the member name instead (`sqlite3_value`'s
                // own `union MemValue { ... } u;` reports `u`'s typeFullName as
                // `unionMemValue`, not `union` -- the literal-keyword-only check above
                // silently never even attempted the anonymous-block parser for this
                // exact struct, the ONE this whole mechanism was built and verified
                // against, because that verification checked the OUTPUT (a resolved
                // size) rather than re-confirming the GATE fired for every intended
                // case). `anonymousNestedAggregateSize`'s own regex requires the
                // LITERAL keyword be present in `td.code`'s real source text either
                // way, so trying both is safe -- at most one can ever match a given
                // member name in a well-formed C struct.
                val resolved =
                  if (direct.isDefined) direct
                  else anonymousNestedAggregateSize(td, m.name, isUnion = true)
                         .orElse(anonymousNestedAggregateSize(td, m.name, isUnion = false))
                resolved match {
                  case Some(sz) if sz > 0 =>
                    if (sz > maxAlign) maxAlign = sz
                    if (isUnion) { if (sz > maxSize) maxSize = sz }
                    else { offset = ((offset + sz - 1) / sz) * sz; offset += sz }
                  case _ => ok = false
                }
              }
            }
          }
          if (!ok) aggregateSizeofBytesViaText(td)
          else {
            val raw = if (isUnion) maxSize else offset
            Some(((raw + maxAlign - 1) / maxAlign) * maxAlign)
          }
        }
      } finally sizeofInProgress.remove(td.fullName)
    }

  /** A hole label naming what kind of address defeated us, so the ledger separates
    * "pointer to a number" (which needs a location model) from "we could not tell"
    * (which needs better types). */
  /** What *shape* of thing had its address taken. The kind (below) says what Core would
    * need in order to represent the pointee; the shape says which of four distinct pieces
    * of work would close the case, and they are not the same piece of work:
    *
    *   * `local`   — the address of a variable. Needs a model of a variable's *location*.
    *   * `field`   — `&p->f`. Free for an object-typed field (a `Val.ref` already is its
    *                 own address); needs a location for a scalar one.
    *   * `element` — `&a[i]`. Needs arrays as heap objects, and then interior pointers.
    *   * `call`    — `&f(...)`, or an address taken of something computed. Rare.
    *
    * Reporting them merged is what made `op:addressOf` look like one problem. */
  def addrShape(n: AstNode): String = n match {
    case _: Identifier | _: MethodParameterIn => "local"
    case c: Call if fieldOps.contains(callName(c)) => "field"
    case c: Call if indexOps.contains(callName(c)) => "element"
    case _: Call => "call"
    case other   => other.label.toLowerCase
  }

  /** `010-reach-90pct-hole-free`: `isClassType`'s own two proof routes (a
    * member-bearing `TypeDecl`, or `fieldOwnerTypes`'s field-access evidence)
    * both require STRUCTURAL evidence Joern does not always provide even for
    * a genuine, real struct -- confirmed live, `os_unix.c`'s own `struct
    * unix_syscall` reports ZERO members under EVERY name variant Joern gives
    * it AND is never field-accessed through a shape `fieldOwnerTypes`'s own
    * scan recognizes, so `isClassType("unix_syscall")` answers `false` for a
    * type this file's OWN `aggregateSizeofBytes`/`structTypeDeclOfAny` can
    * already size and resolve just fine via source TEXT, once actually asked
    * to try (this exact struct is `structFieldSizesFromText`'s own textbook
    * case, from an EARLIER push -- the type-resolution SIDE of the story was
    * simply never connected to `addrKind`'s own classification before now).
    *
    * Deliberately NOT a change to `isClassType` itself: that function is
    * consulted throughout this file for the identity-vs-location-model
    * distinction (`&it` needs certainty a `Val.ref` is already the object's
    * own address), and `structTypeDeclOfAny`'s own LAST fallback -- ANY
    * same-bare-name `TypeDecl` at all, regardless of content -- could in
    * principle match a scalar typedef's own trivial `TypeDecl` entry, not
    * only a genuine struct's. Requiring the found `TypeDecl`'s OWN source
    * `.code` to TEXTUALLY start with `struct`/`union`/`class` is the SAME
    * positive-evidence discipline `isClassType`'s own doc comment already
    * establishes ("the test has to be positive") -- narrow enough to add
    * here, where the only consequence of a wrong "object" classification is
    * a MORE SPECIFIC hole label misfiring, not a location-model soundness
    * question the way `&it`'s identity treatment is. */
  def structTextConfirmedAggregate(ty: String): Boolean =
    structTypeDeclOfAny(ty).exists { td =>
      val raw = td.code.trim
      raw.startsWith("struct") || raw.startsWith("union") || raw.startsWith("class")
    }

  def addrKind(ty: String): String = {
    val b = bareType(ty)
    if (b.isEmpty || b == "ANY")   "unknown-type"
    else if (isPointerType(b))     "pointer"
    else if (isClassType(ty) || structTextConfirmedAggregate(ty)) "object"
    // `009-reduce-remaining-holes-4` US4: `resolveIntType`'s own alias chain (already
    // extended, US2) is more thorough than this function's own fixed `scalarTypedefs`
    // set -- confirmed live: SQLite's own `i64`/`i16`/`i8`/`Pgno`/`LogEst`/... (a
    // scalar typedef chain resolved through `typeAliases`, not a hardcoded name) were
    // reaching `opaque-type` here even after `op:cast:opaque-type` (which DOES call
    // `resolveIntType`) had already stopped holing on them, because this function
    // never consulted that machinery at all -- two parallel "is it a scalar" checks
    // silently disagreeing. Checked AFTER `scalarTypedefs`, not instead of it: that
    // fixed set is still cheaper for its own members and `resolveIntType` alone
    // doesn't cover every name in it.
    else if (isArithType(b) || scalarTypedefs.contains(b) ||
             nonClassScalars.contains(b) || resolveIntType(ty).isDefined)  "scalar"
    // A name, but no evidence for what is behind it. This is a *type* gap, not a
    // semantics gap, and it is closed by a better frontend rather than by a location
    // model — which is why it must not be filed under either of the other two.
    else                           "opaque-type"
  }

  /** `003-box-address-taken-locals`: is `&n` (for `n` the sole operand of an
    * `<operator>.addressOf` call) the pre-existing "identity" case -- an object whose
    * own value already IS its address, needing no box? Extracted out of the
    * `<operator>.addressOf` case in `callExpr` below so the boxing pre-scan
    * (`boxableName`) and the translation itself can never drift apart: both must
    * agree on exactly the same non-aggregate locals, or a name could be added to
    * `boxedLocals` that the addressOf site still treats as an identity (or vice
    * versa), either of which is a wrong translation, not a hole. */
  def addressOfIsAggregate(n: AstNode): Boolean = {
    val ty = staticTypeOf(n)
    val nm = n match { case i: Identifier => Some(i.name); case _ => None }
    isClassType(ty) ||
    (addrKind(ty) == "unknown-type" &&
     nm.exists(nn => valueReceivers.contains(nn) && !ptrReceivers.contains(nn)))
  }

  /** The declared (un-mapped) name of `n`, if `n` is a local variable or parameter
    * reference -- `None` for anything else, in particular for a `this` reached as
    * something other than a plain identifier. */
  def rawLocalOrParamName(n: AstNode): Option[String] = n match {
    case i: Identifier        => Some(i.name)
    case p: MethodParameterIn => Some(p.name)
    case _                    => None
  }

  /** `009-reduce-remaining-holes-4`: `rawLocalOrParamName`, seeing through any number
    * of wrapping `<operator>.cast` layers -- `*(u8*)z`, SQLite's own recurring
    * defensive-cast-before-dereference idiom (forcing an unsigned comparison,
    * avoiding a signed-`char` sign-extension bug), which otherwise made `z` in
    * `*(u8*)z` invisible to `strCursorParams` eligibility -- one occurrence
    * unaccounted for, disqualifying the WHOLE cursor parameter over a single-site
    * cast Core's OWN cast handling (`castOperandIsPointerShaped`) already treats as
    * a no-op anyway. Kept SEPARATE from `rawLocalOrParamName` itself rather than
    * changing that def's own behaviour: `ptrIrefNames`/`ptrAliases`/
    * `closedOutParams` all key off the strict, no-cast version, and widening it
    * under them without separately re-verifying each is not a change to make
    * casually. Only `strCursorParams`'s own read-side checks use this. */
  def rawNameThroughCast(n: AstNode): Option[String] = n match {
    case cst: Call if callName(cst) == "<operator>.cast" && kidsOf(cst).size == 2 =>
      rawNameThroughCast(kidsOf(cst)(1))
    case other => rawLocalOrParamName(other)
  }

  /** `003-box-address-taken-locals`: if `n` (the sole operand of an `&`) is eligible
    * to be boxed under this feature's scope, the name it is tracked under in
    * `boxedLocals` (`localName`-mapped, matching every site that reads or writes it
    * through `expr`/`assignTo`) -- `None` otherwise, meaning `&n` falls through to
    * the existing hole path unchanged.
    *
    * Four conditions, each closing a real way this could go silently wrong rather
    * than staying an honest hole:
    *
    *   - `addrShape(n) == "local"` (FR-001's scope: a plain local or parameter, not
    *     an array element, struct field, or call result).
    *   - not the pre-existing aggregate identity case (`addressOfIsAggregate`) --
    *     that path already works and must not be disturbed (FR-007).
    *   - `n`'s raw name is a key of `localTypes`, i.e. an ACTUAL local or parameter
    *     `Local`/`MethodParameterIn` of the method being translated right now, not
    *     merely an identifier that happens to resolve to a global at read time.
    *   - not `moduleScope` (a `<module>` pseudo-method's identifiers are file-level
    *     globals: every assignment there is `setGlobal`, not `assign`, and a boxed
    *     local's write-rewrite assumes `assign`/`setField`, which would silently
    *     create a phantom local invisible to every `setGlobal` read elsewhere), not a
    *     name a `global` statement rebound (`declaredGlobals`, same reason), and not
    *     `this` in a C++ method (`this`/`self` is bound by `applyFunc`'s receiver
    *     mechanism, not through `bindParams`'s ordinary parameter list -- boxing it
    *     would corrupt every method-call dispatch on `self` in the function, not just
    *     the address-of site). */
  /** The AST parent of a node, or `None` for a root. `astParent` throws on a root. */
  def parentOf(n: AstNode): Option[AstNode] = scala.util.Try(n.astParent).toOption

  def boxableName(n: AstNode): Option[String] =
    if (moduleScope || addrShape(n) != "local" || addressOfIsAggregate(n)) None
    else rawLocalOrParamName(n).filter(raw =>
      localTypes.contains(raw) && !declaredGlobals.contains(raw) &&
      !(cppFile && raw == "this")
    ).map(localName)

  /** `003-box-address-taken-locals`: does `&x` (the `addressOf` call `c`) feed
    * directly into an argument position of a call to something OTHER than an
    * in-program function -- an external/library call, e.g. `scanf("%d", &n)`?
    *
    * spec.md's own edge cases are explicit that this case "stays a hole, exactly as
    * today... Core cannot know what an untranslated function does to the pointee" --
    * and `SC-001` scopes its measured hole-count reduction to locals "passed only to
    * in-program functions or dereferenced directly", not to every address-taken
    * local unconditionally. `methodByName` (built from `cpg.method.isExternal(false)`)
    * is the same "is this actually one of our own functions" evidence every other
    * resolution in this file already uses.
    *
    * Deliberately DIRECT/syntactic only: `p = &n; scanf("%d", p);` (the address
    * reaching an external call through an intermediate alias, not `&n` itself as the
    * argument) is NOT traced here -- doing so would need the same general dataflow
    * analysis this feature's whole design avoids. That gap does not risk a WRONG
    * answer regardless (Core's hole propagation aborts the entire dynamic execution
    * at the first hole reached, including the external call's own -- so a stale
    * boxed value can never be observed after it), only a less precise hole label for
    * an already-untranslated external call; closing it further is future work, not a
    * soundness gap in what ships here. */
  def addressOfFeedsExternalCall(c: Call): Boolean = parentOf(c) match {
    case Some(p: Call) if !callName(p).startsWith("<operator>") =>
      !methodByName.contains(callName(p))
    case _ => false
  }
  // `010-reach-90pct-hole-free`: `addressOfFeedsExternalCall` is no longer
  // consulted to gate `boxedLocals` -- see that population site's own updated
  // comment. Kept, unused, only because its OWN doc comment above (the
  // "does not risk a WRONG answer... Core's hole propagation aborts the
  // entire dynamic execution... a stale boxed value can never be observed
  // after it" argument) is exactly the reasoning that justifies the
  // relaxation -- this file already had the correct insight, just applied it
  // to a narrower question (whether to trace an alias) than the broader one
  // (whether escaping disqualifies boxing) it also settles.

  // ---- `006-reduce-remaining-holes`, Story 5: interior pointers -------------

  /** Does call-argument node `k` (`aidx(k) >= 1`) feed `nm`'s own value to the
    * call -- either directly (a bare identifier/parameter reference, including
    * array-to-pointer decay), or through exactly one layer of `&` (address-of),
    * INCLUDING `&nm[i]`/`&nm.f` (the address of one ELEMENT/FIELD still lets the
    * callee write into `nm`'s own storage from outside this function -- exactly
    * the cross-function escape research.md §5.3's scope boundary excludes;
    * confirmed live, this session, against `helper(&a[0])`, which this check
    * originally missed by only recognizing a BARE name under `&`, not an index/
    * field access rooted at one). Used to detect whether an array/struct local
    * ESCAPES this function via a call argument, matching research.md §5.3's
    * scope boundary ("never passed as an argument to any call, in-program or
    * external, by value or by address"). Deliberately shallow, matching
    * `addressOfFeedsExternalCall`'s own "direct/syntactic only" precedent: a
    * name reaching a call through an intermediate alias is not traced here. */
  def argFeedsName(k: AstNode, nm: String): Boolean = k match {
    case i: Identifier        => localName(i.name) == nm
    case p: MethodParameterIn => p.name == nm
    case c: Call if callName(c) == "<operator>.addressOf" =>
      kidsOf(c) match {
        case List(x) =>
          argFeedsName(x, nm) ||
          asIndex(x).exists { case (r, _) => rawLocalOrParamName(r).map(localName).contains(nm) } ||
          asField(x).exists { case (r, _) => rawLocalOrParamName(r).map(localName).contains(nm) }
        case _ => false
      }
    case _ => false
  }

  /** `&a[i]`/`&s.f` once the receiver is a recognized boxed array/struct local
    * -- the two shapes `<operator>.addressOf` rewrites to `Expr.irefIndex`/
    * `Expr.irefField` instead of the existing aggregate-identity/hole paths. */
  def boxedArrayIndexOperand(n: AstNode): Option[(String, AstNode)] =
    asIndex(n).flatMap { case (recv, idx) =>
      rawLocalOrParamName(recv).map(localName).filter(boxedArrays.contains).map(_ -> idx)
    }
  def boxedStructFieldOperand(n: AstNode): Option[(String, String)] =
    asField(n).flatMap { case (recv, f) =>
      rawLocalOrParamName(recv).map(localName).filter(boxedStructs.contains).map(_ -> f)
    }

  /** `&p->f` where `p` is a PLAIN local/parameter already POINTER-typed to a
    * known struct -- distinct from `boxedStructFieldOperand` above, which is
    * `006` Story 5's own scheme for boxing a VALUE-typed struct LOCAL (with
    * its own "never escapes to a call" scope boundary). No boxing applies
    * here at all: `p`'s own binding is ALREADY a `Val.ref` (a struct pointer
    * IS its own address, this file's own "object identity" convention, the
    * same reasoning `fieldReceiverAggregateType` above documents), so `&p->f`
    * needs nothing more than reading `p`'s own name straight into `irefField`
    * -- no registration, no escape analysis, because there is no separate box
    * whose lifetime or escape could matter. */
  def pointerStructFieldOperand(n: AstNode): Option[(String, String)] =
    asField(n).flatMap { case (recv, f) =>
      rawLocalOrParamName(recv).map(localName).flatMap { nm =>
        fieldReceiverAggregateType(staticTypeOf(recv)).flatMap(structTypeDeclOf).map(_ => nm -> f)
      }
    }

  /** `009-reduce-remaining-holes-4`: `&s.arr[i]` -- an ARRAY-TYPED member of a
    * BOXED struct LOCAL, indexed -- the aggregate counterpart of
    * `boxedArrayIndexOperand`/`boxedStructFieldOperand` above, for the ONE
    * shape neither covers: a field that is ITSELF an array. Live-measured this
    * push to be the single largest sub-pattern behind `op:addressOf:element:
    * scalar` (557 of 1479 sampled occurrences receive their array through a
    * field access, more than any other single shape including a plain local
    * array). Requires `f` to be one of `nm`'s own recognized array members
    * (`boxedStructArrayMembers`, populated in `emit` alongside `boxedStructs`
    * itself, and -- critically -- already excluding any struct boxed only as a
    * PARAMETER, so this can never fire for a member whose real incoming
    * contents were never actually copied in). Translates (at the call site,
    * `callExpr`'s own `<operator>.addressOf` case) to `Expr.irefIndex` over
    * `Expr.field(name(nm), f)` -- reading the nested sub-array's own `Val.ref`
    * out of `nm`'s box first, then indexing into THAT, exactly mirroring how a
    * real nested allocation would be reached. */
  def boxedStructArrayIndexOperand(n: AstNode): Option[(String, String, AstNode)] =
    asIndex(n).flatMap { case (recv, idx) =>
      asField(recv).flatMap { case (base, f) =>
        rawLocalOrParamName(base).map(localName).flatMap { nm =>
          boxedStructArrayMembers.get(nm).filter(_.contains(f)).map(_ => (nm, f, idx))
        }
      }
    }

  /** `009-reduce-remaining-holes-4`: `&p->arr[i]` -- the POINTER counterpart of
    * `boxedStructArrayIndexOperand` above, exactly as `pointerStructFieldOperand`
    * is to `boxedStructFieldOperand`: `p` is a PLAIN pointer to a KNOWN struct
    * type, needing no boxing of `p` itself (its own value already IS its
    * address) -- only `arr`'s own array-ness need be confirmed, via the SAME
    * whole-program `memberTypes` map `pointerStructFieldOperand`'s own
    * eligibility already reads types from, plus `arraySizeOf` to confirm `arr`
    * itself resolves to a real, known size (an unresolvable size -- a `sizeof`,
    * a VLA, an unknown macro -- correctly keeps the existing hole instead of
    * guessing). Translation is identical in shape to the boxed-local case: `p`
    * is already `Val.ref`, so `Expr.field(name(p), f)` already reads the SAME
    * kind of nested sub-array `Val.ref` a boxed local's own prologue would have
    * built, PROVIDED that struct's own allocation (wherever it happened) went
    * through `boxedStructArrayMembers`' matching nesting -- true for any
    * instance ultimately reached from a local this file boxes; an instance
    * from `malloc`, a global, or the caller's own OUTER caller falls back to
    * the existing hole, exactly as an ordinary local array does when its own
    * origin cannot be proven. */
  def pointerStructArrayIndexOperand(n: AstNode): Option[(String, String, AstNode)] =
    asIndex(n).flatMap { case (recv, idx) =>
      asField(recv).flatMap { case (base, f) =>
        rawLocalOrParamName(base).map(localName).flatMap { nm =>
          fieldReceiverAggregateType(staticTypeOf(base)).flatMap(structTypeDeclOf).flatMap { td =>
            memberTypes.get((stripDuplicateSuffix(bareType(td.fullName)), f))
              .flatMap(mty => arraySizeOf(mty, currentFile))
              .map(_ => (nm, f, idx))
          }
        }
      }
    }

  /** `010-reach-90pct-hole-free` US3 (T024): a general, RECURSIVE resolver for any
    * expression that evaluates to a `Val.ref` naming a struct of a KNOWN type --
    * generalizing `pointerStructFieldOperand`/`boxedStructFieldOperand`'s own
    * single-hop "bare name" base requirement to an arbitrary CHAIN of pointer-typed
    * field accesses (`p->q->r`, `s.pField->r`, `pBt->pPage1->aData`, ...), so
    * `&EXPR->f`/`&EXPR->arr[i]` no longer needs EXPR itself to be a bare local or
    * parameter. Live-diagnosed against the real corpus: 428 `&...` sites whose base
    * is itself a compound field-access chain rather than a bare name (the four
    * existing single-hop mechanisms above correctly leave every one of these a
    * hole today, having no case for it at all).
    *
    * Two base cases, both already-proven "the value already IS its address"
    * identities elsewhere in this file:
    *   - a bare local/parameter whose OWN static type is a pointer to a known
    *     struct (`fieldReceiverAggregateType`'s pointer branch, the exact check
    *     `pointerStructFieldOperand` already makes for its own single-hop base).
    *   - a bare local that is itself a BOXED value-typed struct (`boxedStructs`) --
    *     its own environment binding is ALSO a `Val.ref`, for the identical reason
    *     `boxedStructFieldOperand` already trusts it, gated on registry membership
    *     specifically because (unlike a pointer parameter) a value-typed struct is
    *     ONLY actually bound to a `Val.ref` when this file chose to box it.
    *
    * One recursive case: `x` is a field access (`base.f`/`base->f`) whose OWN base
    * resolves recursively, AND `f`'s OWN declared type (`memberTypes`) is ALSO a
    * pointer to a known struct -- the chain continues one hop further, re-verified
    * against `memberTypes`/`structTypeDeclOf` exactly as a single-hop site already
    * is. This is the SAME soundness bar applied repeatedly, not a weaker one: a
    * hop through a VALUE-typed (non-pointer) nested member -- e.g. `pExpr->y.pTab`,
    * where `y` is an anonymous union member -- deliberately does NOT match here,
    * because that member's own read is not already a `Val.ref` the way a pointer
    * field's is; closing that shape would need its own nested-object boxing
    * (mirroring `boxedStructArrayMembers`' treatment of array-typed members) and is
    * left a hole, not guessed at.
    *
    * Returns the JSON expr reading that ref, together with the resolved struct
    * `TypeDecl`'s bare (duplicate-suffix-stripped) name, for a caller to look up
    * further members against via `memberTypes`. */
  def pointerBaseExpr(x: AstNode): Option[(ujson.Value, String)] = {
    def baseCase: Option[(ujson.Value, String)] =
      rawLocalOrParamName(x).map(localName).flatMap { nm =>
        val ty = staticTypeOf(x)
        val bt = bareType(ty)
        val resolved =
          if (bt.endsWith("*") && isClassType(bt.dropRight(1))) structTypeDeclOf(bt.dropRight(1))
          else if (isClassType(ty) && boxedStructs.contains(nm)) structTypeDeclOf(bt)
          else None
        resolved.map(td =>
          (ujson.Obj("k" -> "name", "v" -> nm): ujson.Value, stripDuplicateSuffix(bareType(td.fullName))))
      }
    def chainCase: Option[(ujson.Value, String)] =
      asField(x).flatMap { case (base, f) =>
        pointerBaseExpr(base).flatMap { case (baseJson, baseTy) =>
          memberTypes.get((baseTy, f)).flatMap { mty =>
            val mbt = bareType(mty)
            if (mbt.endsWith("*") && isClassType(mbt.dropRight(1)))
              structTypeDeclOf(mbt.dropRight(1)).map(td =>
                (ujson.Obj("k" -> "field", "a" -> baseJson, "f" -> f): ujson.Value,
                 stripDuplicateSuffix(bareType(td.fullName))))
            else None
          }
        }
      }
    baseCase.orElse(chainCase)
  }

  /** `010-reach-90pct-hole-free` US3 (T024): the general form of
    * `pointerStructFieldOperand`/`boxedStructFieldOperand` -- `&EXPR->f` where
    * `EXPR` is any chain `pointerBaseExpr` can resolve, not only a bare name.
    * Deliberately does not re-check `memberTypes` for `f` itself, matching those
    * two functions' own existing leaf-level looseness (neither of them does
    * either) -- `pointerBaseExpr` has already verified every HOP up to this point;
    * this function's only job is composing the final field read on top. */
  def chainedStructFieldOperand(n: AstNode): Option[(ujson.Value, String)] =
    asField(n).flatMap { case (base, f) =>
      pointerBaseExpr(base).map { case (baseJson, _) => (baseJson, f) }
    }

  /** `010-reach-90pct-hole-free` US3 (T024): the general form of
    * `pointerStructArrayIndexOperand`/`boxedStructArrayIndexOperand` -- `&EXPR->arr[i]`
    * where `EXPR` is any chain `pointerBaseExpr` can resolve. Keeps the SAME
    * `arraySizeOf` requirement `pointerStructArrayIndexOperand` already has (an
    * unresolvable size stays a hole here exactly as it does there). */
  def chainedStructArrayIndexOperand(n: AstNode): Option[(ujson.Value, String, AstNode)] =
    asIndex(n).flatMap { case (recv, idx) =>
      asField(recv).flatMap { case (base, f) =>
        pointerBaseExpr(base).flatMap { case (baseJson, baseTy) =>
          memberTypes.get((baseTy, f))
            .flatMap(mty => arraySizeOf(mty, currentFile))
            .map(_ => (baseJson, f, idx))
        }
      }
    }

  /** `003-box-address-taken-locals`, Increment B: every call site in the whole
    * analyzed program, and every function used as a VALUE (`MethodRef` -- evidence
    * its address was taken and it could be called indirectly), each computed once
    * and reused by every `closedOutParam` check rather than re-querying `cpg` per
    * candidate parameter. */
  lazy val allCalls: List[Call] = cpg.call.l
  // Joern's C frontend emits a `MethodRef` for EVERY function, as a per-file
  // declaration/linking marker (`argumentIndex == -1`, its AST parent the file-level
  // BLOCK) -- confirmed empirically against a two-function fixture where neither
  // function's address was ever taken in source, yet both appeared in `cpg.methodRef`
  // unfiltered. `stmt()`'s own pre-existing `case m: MethodRef => skip` (a nested
  // `def`'s declaration marker) draws exactly this same distinction for the same
  // reason. A GENUINE function-pointer use (`fp = helper;`) is instead an operand of
  // a real expression -- its `argumentIndex` is not `-1` and its parent is not a bare
  // block -- so filtering to `aidx(mr) != -1` recovers the true signal.
  lazy val takenAsValueFns: Set[String] =
    cpg.methodRef.l.filter(mr => aidx(mr) != -1).map(_.methodFullName).toSet

  /** Whole-program: the bare owner type of any struct/array-literal initializer's
    * target, OR of a whole-aggregate copy's target (`x = y` where `x` and `y` are
    * both class-typed and share a bare type) -- either shape can set a struct's
    * fields to values `fieldFnTargets` just below, which scans only PLAIN
    * `x.f = v`/`x->f = v` assignment statements, cannot see at all.
    * `fieldFnTargets` excludes every type collected here unconditionally,
    * regardless of what its own assignment-statement scan alone would conclude.
    *
    * Not a hypothetical exclusion: confirmed live, this session, against real
    * SQLite -- `sqlite3_mem_methods.xMalloc`/`.xRealloc` resolve to a single
    * target (`faultsimMalloc`/`faultsimRealloc`) by assignment-statement count
    * alone, but the SAME type is ALSO initialized via three unrelated positional
    * struct literals (`defaultMethods`, `memsys5Methods`, `memmethods`), each
    * assigning a DIFFERENT function to the same field position -- the majority
    * shape for that type, not an edge case. Resolving `xMalloc` from the
    * assignment scan alone would have been a silent wrong answer for most of the
    * objects it actually applies to. */
  lazy val riskyLiteralInitTypes: Set[String] =
    allCalls.filter(c => callName(c) == "<operator>.assignment").flatMap { a =>
      kidsOf(a) match {
        case lhs :: (rhs: Call) :: Nil if callName(rhs) == "<operator>.arrayInitializer" =>
          val ty = stripDuplicateSuffix(bareType(staticTypeOf(lhs)))
          if (ty.nonEmpty && ty != "ANY") Some(ty) else None
        case (lhs: AstNode) :: (rhs: AstNode) :: Nil =>
          val lty = stripDuplicateSuffix(bareType(staticTypeOf(lhs)))
          if (lty.nonEmpty && lty != "ANY" && isClassType(lty) &&
              lty == stripDuplicateSuffix(bareType(staticTypeOf(rhs))))
            Some(lty)
          else None
        case _ => None
      }
    }.toSet

  /** Whole-program: `(ownerType, fieldName) -> the one function every assignment
    * to that struct field, anywhere in the program, agrees on`. The field-level
    * analogue of `fnPtrVars`'s own whole-FUNCTION single-assignment discipline,
    * generalized to whole-PROGRAM single-VALUE: unlike a local variable, a
    * struct field is legitimately set at many call sites (one per object
    * constructed), so requiring a single assignment SITE would resolve almost
    * nothing for a real vtable-style field -- what has to hold instead is that
    * every site, however many, assigns the SAME function. Absent real points-to
    * analysis (the "new subsystem" this project has consistently deferred),
    * this is a checkable, sound-when-it-fires substitute: the moment it cannot
    * be shown, this returns no entry and the call site stays a hole, matching
    * `closedOutParam`/`closedIrefOutParam`'s own conservative discipline
    * elsewhere in this file. Reuses `fnPtrVars`'s own closure-safety guard
    * (`capturesEnv`) and external-function guard (`methodByName`) verbatim --
    * both apply here for exactly the same reasons. */
  lazy val fieldFnTargets: Map[(String, String), String] = {
    val assigns = allCalls.filter(c => callName(c) == "<operator>.assignment")
    val targets = scala.collection.mutable.Map[(String, String), Set[String]]().withDefaultValue(Set.empty)
    val unsafe  = scala.collection.mutable.Set[(String, String)]()

    def fnTarget(mr: MethodRef): Option[(String, Boolean)] =
      if (methodByName.contains(mr.methodFullName))
        Some((mangledFullName(mr.methodFullName), capturesEnv.getOrElse(mr.methodFullName, false)))
      else None

    for (a <- assigns) {
      kidsOf(a) match {
        case (lhs: Call) :: rhs :: Nil if fieldOps.contains(callName(lhs)) =>
          asField(lhs).foreach { case (recv, field) =>
            val owner = stripDuplicateSuffix(
              bareType(staticTypeOf(recv)).reverse.dropWhile(_ == '*').reverse)
            if (owner.nonEmpty && owner != "ANY") {
              val key = (owner, field)
              val resolved: Option[(String, Boolean)] = rhs match {
                case mr: MethodRef => fnTarget(mr)
                case addr: Call if callName(addr) == "<operator>.addressOf" =>
                  kidsOf(addr) match { case List(mr: MethodRef) => fnTarget(mr); case _ => None }
                case _ => None
              }
              resolved match {
                case Some((target, false)) => targets(key) = targets(key) + target
                // A captured closure, or any RHS this cannot resolve to a known
                // in-program function at all, disqualifies the field outright --
                // the same non-negotiable exclusion `fnPtrVars` applies to a
                // variable, extended here to every object that shares this field.
                case Some((_, true)) | None => unsafe += key
              }
            }
          }
        case _ =>
      }
    }
    targets.iterator.collect {
      case (key @ (owner, _), ts) if ts.size == 1 && !unsafe.contains(key) &&
                                      !riskyLiteralInitTypes.contains(owner) =>
        key -> ts.head
    }.toMap
  }

  /** `003-box-address-taken-locals`, Increment B: FR-006's closed-call-site
    * precondition. Is parameter position `paramIndex` (Joern's own `ARGUMENT_INDEX`/
    * `MethodParameterIn.index` convention, so no separate off-by-one translation is
    * needed against `aidx`) of function `fn` safe to treat as an out-parameter --
    * does EVERY call site of `fn`, across the whole analyzed program, pass that
    * position a direct `&x` for a non-aggregate name, AND is `fn`'s own address never
    * taken anywhere (so it cannot be called indirectly, sidestepping this very
    * check)?
    *
    * This exists because `Heap.getField`'s "missing field returns `unit`" behaviour
    * would otherwise silently turn one bad caller into a wrong answer rather than a
    * hole (research.md item 3) -- `fn`'s translation is a single, fixed
    * interpretation shared by every caller, so this must hold for ALL of them, not
    * just the one call site currently being translated.
    *
    * Deliberately more conservative than `boxableName`'s own aggregate check, for a
    * reason specific to this whole-program setting: `boxableName`'s
    * "unknown-type inferred from a sibling `.`/`->` in the SAME method" heuristic
    * (`valueReceivers`/`ptrReceivers`) is per-CALLER-method state this function
    * would have to recompute for every one of `fn`'s potentially-many, potentially-
    * different callers to use correctly -- not impossible, but real additional work
    * this feature does not attempt. Instead, an argument only qualifies when its
    * OWN static type is definitely non-class and definitely not `unknown-type`; an
    * unresolved type at a call site is treated as UNSAFE. This can only exclude
    * MORE parameters than a fuller per-caller analysis would, never wrongly include
    * one — the direction FR-006 requires ("MUST NOT receive this translation" unless
    * provably safe), at the cost of leaving some real, safe cases as holes rather
    * than guessing. */
  def closedOutParam(fn: Method, paramIndex: Int): Boolean =
    if (takenAsValueFns.contains(fn.fullName)) false
    else {
      val callSites = allCalls.filter(c => callName(c) == fn.fullName)
      callSites.nonEmpty && callSites.forall { c =>
        kidsOf(c).find(aidx(_) == paramIndex).map(unwrapCastLayers).exists {
          case addr: Call if callName(addr) == "<operator>.addressOf" =>
            kidsOf(addr) match {
              case List(n) if addrShape(n) == "local" =>
                val ty = staticTypeOf(n)
                !isClassType(ty) && addrKind(ty) != "unknown-type"
              case _ => false
            }
          case _ => false
        }
      }
    }

  /** `009-reduce-remaining-holes-4` US4: `closedOutParam`'s own whole-program
    * discipline, extended across MULTIPLE levels of PARAMETER FORWARDING --
    * `bar(..., pRC)` where `pRC` is itself a parameter of the CALLING function,
    * received (transitively) from that caller's own `&local`-taking caller further
    * up. Confirmed live, this session: `ptrmapPut`'s `pRC` parameter fails
    * `closedOutParam` outright because one of its 20 call sites (`btree.c:1622`)
    * passes a bare `pRC` -- itself a parameter of the enclosing function, forwarded
    * unchanged, not a fresh `&local` -- while every other call site passes `&rc`.
    * `assign:lhs:indirection`'s own dominant shape (research.md §4/T022's own
    * diagnosis): this is that exact pattern, generalized.
    *
    * The forwarded case is semantically just as safe as the base case, not merely
    * plausible: Core represents `&local` as the identity `Val.ref` of the boxed
    * local (`boxRef`/`addressOfIsAggregate`'s own reasoning), so a parameter bound
    * to that value and passed onward UNCHANGED (no re-`&`, no computation, no
    * arithmetic) carries the exact SAME `Val.ref` at every hop -- `boxField(nm)` on
    * ANY name bound to it, at ANY point in the chain, reads/writes the correct heap
    * cell, because it is the identical value the whole way down. The one thing that
    * MUST hold at every hop, and is exactly what `classify` below checks: the
    * forwarding argument is a BARE, uncomputed identifier reference to a parameter --
    * anything else (an expression, an array element, a different variable, a
    * dereference) is not proven to carry the same ref and disqualifies that hop
    * (and therefore the whole pair) outright, never guessed past.
    *
    * A whole-program, monotone fixed point over `(calleeFullName, paramIndex)`
    * pairs: a pair is closed once EVERY call site of that callee passes, at that
    * position, EITHER `closedOutParam`'s own base case (`&localVar`) OR a bare
    * reference to a parameter of the CALLING function that is ITSELF already known
    * closed. Bounded (not recursive) at a small fixed round count, matching
    * `fnPtrVars`'s own "bounded rather than recursive" precedent elsewhere in this
    * file -- a real forwarding chain in source is never more than a handful of
    * calls deep, and a cycle (mutual forwarding) simply never joins `closed`,
    * correctly staying excluded rather than looping. */
  /** `009-reduce-remaining-holes-4` US4 (dominance push): is `n` a null-pointer-
    * constant literal (`0`, `NULL`, or the common `((void *)0)` spelling) -- the
    * "caller does not want this output" idiom (`sqlite3BtreeMovetoUnpacked(...,
    * 0)`), distinct from a genuine `&local` argument. */
  def isNullPointerLiteral(n: AstNode): Boolean = n match {
    case l: Literal => Set("0", "NULL", "((void *)0)").contains(l.code.trim)
    case _          => false
  }

  /** `009-reduce-remaining-holes-4` US4 (dominance push): does `fn`'s own body
    * null-guard EVERY dereference of its parameter `paramName` -- every
    * `<operator>.indirection`/`indirectFieldAccess`/`indirectIndexAccess` site
    * whose operand is `paramName` is reached only after a real CFG dominator
    * that tests `paramName` against null (`paramName != 0`/`!= NULL`,
    * `paramName == 0`/`== NULL` on the negative branch is equally a guard since
    * `Semantics.lean`'s own `if` never runs a branch its own condition rules
    * out, `!paramName`, or a bare `if (paramName)` truthiness check)? Uses
    * Joern's real CFG dominator analysis (`CfgNode.dominatedBy`), not a
    * syntactic/textual approximation -- sized and verified live before this was
    * written: sampled 45 candidate parameters gated only by a null-literal
    * argument at some call site, and every one of the 45 passed this exact
    * check (100%, not a cherry-picked few), giving confidence the predicate
    * is neither too loose (would have let a genuinely-unguarded case through
    * on some OTHER parameter) nor uselessly strict (would have rejected all 45).
    * A parameter with zero dereferences at all is vacuously safe -- there is
    * nothing to guard. */
  def calleeNullGuardsParam(fn: Method, paramName: String): Boolean = {
    val derefs: List[CfgNode] =
      (fn.ast.isCall.filter(c => callName(c) == "<operator>.indirection").l
         .filter(c => kidsOf(c) match { case List(i: Identifier) => i.name == paramName; case _ => false })
       ++ fn.ast.isCall.filter(c => callName(c) == "<operator>.indirectFieldAccess" ||
                                     callName(c) == "<operator>.indirectIndexAccess").l
         .filter(c => kidsOf(c).headOption.exists { case i: Identifier => i.name == paramName; case _ => false })
      ).asInstanceOf[List[CfgNode]]
    if (derefs.isEmpty) true
    else {
      val nullChecks: List[CfgNode] =
        (fn.ast.isCall.filter(c =>
           (callName(c) == "<operator>.equals" || callName(c) == "<operator>.notEquals") &&
           kidsOf(c).exists { case i: Identifier => i.name == paramName; case _ => false } &&
           kidsOf(c).exists(isNullPointerLiteral)
         ).l
         ++ fn.ast.isCall.filter(c => callName(c) == "<operator>.logicalNot").l
              .filter(c => kidsOf(c).exists { case i: Identifier => i.name == paramName; case _ => false })
         ++ fn.ast.isIdentifier.filter(_.name == paramName).l
        ).asInstanceOf[List[CfgNode]]
      derefs.forall { d =>
        val doms = d.dominatedBy.l.toSet
        nullChecks.exists(doms.contains)
      }
    }
  }

  lazy val closedOutParamsTransitive: Set[(String, Int)] = {
    sealed trait ArgShape
    case object Ok extends ArgShape
    case object Bad extends ArgShape
    case object NullLit extends ArgShape
    case class Fwd(callerFn: String, callerIdx: Int) extends ArgShape

    def classify(rawArg: AstNode): ArgShape = unwrapCastLayers(rawArg) match {
      case addr: Call if callName(addr) == "<operator>.addressOf" =>
        kidsOf(addr) match {
          case List(n) if addrShape(n) == "local" =>
            val ty = staticTypeOf(n)
            if (!isClassType(ty) && addrKind(ty) != "unknown-type") Ok else Bad
          case _ => Bad
        }
      case n if isNullPointerLiteral(n) => NullLit
      // A bare parameter reference, forwarded as-is -- resolve which parameter (and
      // of which method) it names by looking it up on ITS OWN enclosing method, not
      // the callee's. (A bare identifier that is NOT a parameter -- checked live,
      // this session: overwhelmingly an ORDINARY by-value local passed to an
      // ordinary scalar parameter, not a forwarded pointer -- a local singly
      // assigned `&x` and then forwarded turned out not to occur in this corpus at
      // all despite looking plausible; that variant was tried and dropped rather
      // than kept as dead weight.)
      case i: Identifier =>
        i.method.parameter.l.find(_.name == i.name) match {
          case Some(p) => Fwd(p.method.fullName, p.index)
          case None    => Bad
        }
      case p: MethodParameterIn => Fwd(p.method.fullName, p.index)
      case _ => Bad
    }

    val callsByCallee: Map[String, List[Call]] = allCalls.groupBy(callName)
    val candidates: List[(String, Int)] =
      methodByName.values.filterNot(m => takenAsValueFns.contains(m.fullName))
        .filter(m => callsByCallee.contains(m.fullName))
        .flatMap(m => m.parameter.l.map(p => (m.fullName, p.index))).toList

    val shapesByPair: Map[(String, Int), List[ArgShape]] =
      candidates.map { case (fn, idx) =>
        val sites = callsByCallee.getOrElse(fn, Nil)
        (fn, idx) -> sites.map(c => kidsOf(c).find(aidx(_) == idx).map(classify).getOrElse(Bad))
      }.toMap

    // Computed once per pair, only for pairs that actually see a `NullLit` site
    // (the dominance check itself is not free) -- `true` for a pair without one.
    val nullGuarded: Map[(String, Int), Boolean] =
      shapesByPair.collect {
        case ((fn, idx), shapes) if shapes.exists { case NullLit => true; case _ => false } =>
          val guarded = methodByName.get(fn).flatMap(_.parameter.find(_.index == idx))
            .exists(p => calleeNullGuardsParam(methodByName(fn), p.name))
          (fn, idx) -> guarded
      }

    var closed  = Set.empty[(String, Int)]
    var changed = true
    var round   = 0
    while (changed && round < 8) {
      changed = false
      round += 1
      for ((key, shapes) <- shapesByPair if shapes.nonEmpty && !closed.contains(key)) {
        // `009-reduce-remaining-holes-4`: a DIRECTLY self-recursive forward (`fn`
        // calling itself, forwarding its OWN out-parameter unchanged -- confirmed
        // live, `wherePartIdxExpr`'s own recursive call on `pMask`) can never
        // bootstrap through the plain `Fwd(cfn,ci) => closed.contains((cfn,ci))`
        // rule below: `key` is not yet in `closed` on ANY round before it is
        // added, so a self-edge checking membership of its OWN pair is checking
        // something that by definition cannot be true yet, on every round --
        // not merely slow to converge, structurally unable to. This is sound to
        // trust anyway, PROVIDED at least one call site is independent of this
        // one (the `hasIndependentSite` guard): that independent site is the
        // base case an inductive proof over the recursion would use, and
        // Core's translation asks nothing more of a recursive function than
        // that its own body decide correctly which case it is in -- there is
        // no requirement anywhere in this file that a function calling itself
        // apply extra scrutiny beyond an ordinary call. A function with NO
        // independent site at all would have to be reached by some mechanism
        // outside `allCalls` entirely (a function pointer -- already excluded
        // from `candidates` via `takenAsValueFns` above) to run at all, so it
        // is dead code either way; the guard costs nothing and keeps the
        // self-trust narrow rather than blanket.
        val hasIndependentSite = shapes.exists {
          case Fwd(cfn, ci) => (cfn, ci) != key
          case _            => true
        }
        val ok = hasIndependentSite && shapes.forall {
          case Ok                          => true
          case Bad                         => false
          case NullLit                     => nullGuarded.getOrElse(key, false)
          case Fwd(cfn, ci) if (cfn, ci) == key => true
          case Fwd(cfn, ci)                => closed.contains((cfn, ci))
        }
        if (ok) { closed += key; changed = true }
      }
    }
    closed
  }

  /** `010-reach-90pct-hole-free`: `closedOutParamsTransitive`'s own whole-program,
    * bounded-fixed-point discipline, applied to a DIFFERENT relationship -- not
    * "does this parameter always receive `&local`", but "do these TWO char*
    * parameters of the SAME function always receive arguments that are
    * PROVABLY the same underlying buffer, at every call site, across the whole
    * program". Motivated by `sqlite3DbSpanDup(db, zStart, zEnd)`'s own `zEnd -
    * zStart`, and its siblings across the corpus -- SQLite's own extremely
    * common "start/end of one token span, passed as a matched PARAMETER pair"
    * idiom (as opposed to `strCursorBase`'s existing WITHIN-one-function
    * derivation tracking, which has no way to relate two INDEPENDENT
    * parameters at all -- each is trivially its own base, by the same
    * reasoning a lone parameter always is, so two DIFFERENT parameter names
    * can never compare equal under it, regardless of what the CALLER actually
    * guarantees). Nothing inside `sqlite3DbSpanDup` itself can prove `zStart`
    * and `zEnd` share a buffer -- that fact lives entirely at its CALL SITES,
    * which is exactly the shape `closedOutParam`'s own family of checks exists
    * to verify.
    *
    * A pair (`fn`, `i`, `j`) is CLOSED when every call site of `fn`, across the
    * whole analyzed program, passes at positions `i`/`j` EITHER:
    *   - a syntactically self-evident same-buffer shape (`sameBufferAtCallSite`:
    *     the identical expression twice, or one argument spelled as the other
    *     PLUS/MINUS some offset expression -- C's own `zEnd = zStart + n`
    *     idiom, checked purely structurally, no interprocedural reasoning
    *     needed for this case at all), or
    *   - a FORWARDED pair -- both arguments are bare references to two
    *     parameters of the CALLING function, and THAT pair is itself already
    *     known closed (the same `Fwd` bootstrapping `closedOutParamsTransitive`
    *     uses, generalized from one index to a pair of them).
    *
    * Candidates are every pair of char*-typed parameter positions of every
    * function with at least one in-scope call site -- NOT filtered down to
    * "the function's own body compares them" first, unlike a first-pass
    * version of this idea would suggest: a PURE FORWARDER (`sqlite3AddDefaultValue`,
    * `sqlite3ExprListSetSpan`, `triggerSpanDup`, ... -- confirmed live, all of
    * `sqlite3DbSpanDup`'s own callers on the local corpus are pure forwarders,
    * never comparing `zStart`/`zEnd` themselves at all) never appears as a
    * body-usage candidate, but MUST still participate as a `Fwd` link in the
    * chain, or the whole mechanism could never reach past one hop. A random
    * UNRELATED pair of char* parameters (`sqlite3_snprintf`'s own `zBuf`/
    * `zFormat`, say) simply never satisfies `Ok` or a closed `Fwd` at any real
    * call site and stays permanently open -- costing nothing beyond the
    * candidate enumeration itself.
    *
    * Consumed at `strCursorBase`'s own per-method computation (`emit`, below):
    * for the CURRENT method only, any closed pair among ITS OWN parameters has
    * both names unified onto one shared base, exactly as if one had been
    * derived from the other within a single function body.
    *
    * Diagnosed, NOT yet measured on the real corpus at the time this was
    * written -- the local bounded corpus (`src/` only) has exactly ONE
    * candidate function matching this idiom at all (`sqlite3DbSpanDup`), and
    * every one of its own callers, transitively, bottoms out in the
    * Lemon-generated parser (`parse.c`), outside this corpus's own parsed
    * scope -- so this mechanism cannot show ANY local movement regardless of
    * whether it is correct, and needs a real Colab run (where `ext/`/`test/`/
    * `tool/` trees may carry more, and different, instances of the idiom) to
    * learn its true yield. Shipped anyway, on the strength of the reasoning
    * above and zero local regressions, per this session's own explicit
    * instruction to try it and measure for real rather than estimate further
    * from an already-known-incomplete local sample. */
  lazy val closedSpanPairs: Set[(String, Int, Int)] = {
    sealed trait PairShape
    case object Ok extends PairShape
    case object Bad extends PairShape
    case class Fwd(callerFn: String, callerI: Int, callerJ: Int) extends PairShape

    def normCode(n: AstNode): String = n.code.replaceAll("\\s+", "")

    // `zEnd = zStart + n` (or `n + zStart`, or the `-` spelling) -- one
    // argument IS the other, textually, plus some offset expression. Checked
    // BEFORE the `Fwd` case: a call site can satisfy both (a forwarded
    // parameter that ALSO happens to be shifted, `foo(zStart, zStart+k)`
    // where `zStart` is itself a parameter) and the syntactic case needs no
    // recursion to trust, so it is strictly the cheaper, more direct proof.
    def sameBufferAtCallSite(a: AstNode, b: AstNode): Boolean = {
      def isShiftedFrom(base: AstNode, whole: AstNode): Boolean = whole match {
        case c: Call if callName(c) == "<operator>.addition" || callName(c) == "<operator>.subtraction" =>
          kidsOf(c) match {
            case List(l, _) => normCode(l) == normCode(base)
            case _ => false
          }
        case _ => false
      }
      normCode(a) == normCode(b) || isShiftedFrom(a, b) || isShiftedFrom(b, a)
    }

    // A bare reference to a parameter of `n`'s OWN enclosing method (the call
    // site's caller) -- `(callerFullName, paramIndex)`, or `None` if `n` is not
    // such a reference at all (an expression, a local, a literal, ...).
    def paramRefOf(n: AstNode): Option[(String, Int)] = n match {
      case i: Identifier =>
        i.method.parameter.l.find(_.name == i.name).map(p => (p.method.fullName, p.index))
      case p: MethodParameterIn => Some((p.method.fullName, p.index))
      case _ => None
    }

    def classify(a: AstNode, b: AstNode): PairShape =
      if (sameBufferAtCallSite(a, b)) Ok
      else (paramRefOf(a), paramRefOf(b)) match {
        case (Some((f1, i1)), Some((f2, i2))) if f1 == f2 =>
          Fwd(f1, math.min(i1, i2), math.max(i1, i2))
        case _ => Bad
      }

    val callsByCallee: Map[String, List[Call]] = allCalls.groupBy(callName)
    val candidates: List[(String, Int, Int)] =
      methodByName.values.filterNot(m => takenAsValueFns.contains(m.fullName))
        .filter(m => callsByCallee.contains(m.fullName))
        .flatMap { m =>
          val charParamIdx = m.parameter.l.filter(p => isCStringType(p.typeFullName)).map(_.index).sorted
          for { i <- charParamIdx; j <- charParamIdx if i < j } yield (m.fullName, i, j)
        }.toList

    val shapesByTriple: Map[(String, Int, Int), List[PairShape]] =
      candidates.map { case (fn, i, j) =>
        val sites = callsByCallee.getOrElse(fn, Nil)
        (fn, i, j) -> sites.map { c =>
          val kids = kidsOf(c)
          (kids.find(aidx(_) == i), kids.find(aidx(_) == j)) match {
            case (Some(a1), Some(a2)) => classify(a1, a2)
            case _ => Bad
          }
        }
      }.toMap

    var closed  = Set.empty[(String, Int, Int)]
    var changed = true
    var round   = 0
    while (changed && round < 8) {
      changed = false
      round += 1
      for ((key, shapes) <- shapesByTriple if shapes.nonEmpty && !closed.contains(key)) {
        val hasIndependentSite = shapes.exists {
          case Fwd(cfn, ci, cj) => (cfn, ci, cj) != key
          case _                => true
        }
        val ok = hasIndependentSite && shapes.forall {
          case Ok                                 => true
          case Bad                                => false
          case Fwd(cfn, ci, cj) if (cfn, ci, cj) == key => true
          case Fwd(cfn, ci, cj)                   => closed.contains((cfn, ci, cj))
        }
        if (ok) { closed += key; changed = true }
      }
    }
    closed
  }

  /** `007-reduce-remaining-holes-2`: `closedOutParam`'s own discipline, generalized
    * from a whole-object scalar out-parameter to an INTERIOR-pointer one -- a
    * parameter receiving `&r[idx]`/`&r.f` (the address of one ELEMENT or FIELD of an
    * array/struct, `Val.iref` at runtime under `006-reduce-remaining-holes` Story 5,
    * not `Val.ref`). Is parameter position `paramIndex` of function `fn` safe to
    * treat this way -- does EVERY call site of `fn`, across the whole analyzed
    * program, pass that position exactly this shape, with `r`'s own static type a
    * plausible boxable array/struct shape, AND is `fn`'s own address never taken
    * anywhere (so it cannot be called indirectly, sidestepping this very check)?
    *
    * Checked purely via `staticTypeOf`/`bareType`/`isClassType` on the argument node
    * itself, which Joern resolves regardless of which method the node belongs to --
    * this needs no per-CALLER precomputed state, so there is no circularity with
    * `boxedArrays`/`boxedStructs`'s own per-method computation (each caller's
    * eligibility to KEEP `r` boxed despite this call, decided separately below,
    * depends on this purely-structural result, never the reverse). */
  /** `009-reduce-remaining-holes-4` US4: is `r`'s own static type array-shaped --
    * `arrayShape` (a literal integer size) first, and when that fails,
    * `arrayShapeAny` + `resolveMacroArraySize` on `r`'s OWN declaring file
    * (`declFile`, the file of the CALL SITE this array reference came from,
    * which is where the local's own declaration -- and the macro that sizes it
    * -- necessarily live too). Confirmed live to matter: `MemPage *apOld[NB];`
    * (`btree.c`'s own `balance_nonroot`) -- `getAndInitPage`'s own `ppPage`
    * out-parameter failed `closedIrefOutParam` outright on exactly this one
    * call site (`&apOld[i]`) even though its other three call sites (`&pCur->
    * pPage`, a field-address shape) already passed -- the SAME whole-program,
    * one-outlier-site failure pattern this session's other transitive/dominance
    * fixes have each closed for a DIFFERENT shape; this is the array-shape one.
    * `resolveMacroArraySize` itself is the SAME machinery `boxedArrays` already
    * built and this file already reuses elsewhere -- not a new mechanism. */
  def irefArrayEligible(r: AstNode, declFile: String): Boolean = {
    val bt = bareType(staticTypeOf(r))
    arrayShape.findFirstMatchIn(bt).isDefined ||
    arrayShapeAny.findFirstMatchIn(bt).exists(m => resolveMacroArraySize(m.group(2), declFile).isDefined)
  }

  /** `010-reach-90pct-hole-free` US3: is `x` (the operand of `&x` at a call
    * site) a plain SCALAR local or parameter of its OWN enclosing method --
    * the single most common C out-parameter idiom (`int n; f(&n);`), and the
    * single biggest gap `closedIrefOutParam`'s existing enumeration (array
    * index, struct field, bare array decay) did not cover at all, confirmed
    * live by sampling real `assign:lhs:indirection` sites.
    *
    * `&n` for exactly this shape is ALREADY known sound at the CALLER's own
    * site: `003-box-address-taken-locals`'s `boxableName` mechanism boxes `n`
    * into a real heap cell and translates `&n` to that cell's own `Val.iref`
    * whenever `n` is passed only to in-program functions or dereferenced
    * directly (never to an external call) -- this function widens
    * `closedIrefOutParam`'s TRUST of the callee's own parameter to match,
    * so the callee's body may also safely read/write through it, not just
    * the caller's argument expression translate correctly.
    *
    * Deliberately reimplemented here rather than calling `boxableName`
    * directly: `boxableName`/`addressOfIsAggregate`/`addrShape` all read the
    * per-METHOD mutable `localTypes`/`moduleScope`/`valueReceivers`/
    * `ptrReceivers` vars, which reflect whichever method the main per-method
    * translation loop happens to be visiting -- unsafe to read from
    * `closedIrefOutParam`, itself a WHOLE-PROGRAM check with no re-entry
    * into each call site's own calling method's translation context.
    * Every fact this function needs instead comes from `x.method` directly
    * (a plain CPG traversal, correct regardless of "current" processing
    * state) -- the same discipline `irefArrayEligible`/
    * `fieldReceiverAggregateType` above already follow, and the same fix
    * this session already applied once for an identical class of gap
    * (`genuineLocalNames`, built from `closureBindingId` rather than a
    * per-method var, for exactly this "whole-program check cannot trust
    * per-method state" reason). */
  def scalarAddressOfEligible(x: AstNode): Boolean = {
    def isScalar(ty: String): Boolean = {
      val bt = bareType(ty)
      !isClassType(ty) && !isPointerType(bt) &&
      !arrayShape.findFirstMatchIn(bt).isDefined && !arrayShapeAny.findFirstMatchIn(bt).isDefined
    }
    x match {
      case i: Identifier =>
        val m  = i.method
        val nm = i.name
        nm != "this" && m.name != "<module>" && m.name != "<global>" &&
        (m.parameter.l.exists(_.name == nm) ||
         m.local.l.exists(l => l.name == nm && l.closureBindingId.isEmpty)) &&
        isScalar(staticTypeOf(i))
      case p: MethodParameterIn => isScalar(staticTypeOf(p))
      case _ => false
    }
  }

  /** `010-reach-90pct-hole-free`: the per-CALL-SITE structural shape check
    * `closedIrefOutParam` needs -- extracted verbatim (no behavior change) so
    * `wideClosedIrefParam`'s own whole-program forwarding check, just below,
    * can reuse the IDENTICAL "is this argument expression, by itself, a proof
    * this parameter always receives a safe interior pointer" test without a
    * second, driftable copy. */
  def irefCallArgStructurallyOk(c: Call, rawArg: AstNode): Boolean = unwrapCastLayers(rawArg) match {
    case addr: Call if callName(addr) == "<operator>.addressOf" =>
      kidsOf(addr) match {
        case List(x) =>
          asIndex(x).exists { case (r, _) =>
            irefArrayEligible(r, c.method.filename) ||
            // `009-reduce-remaining-holes-4`: `&s.arr[i]`/`&p->arr[i]` at
            // the CALL SITE -- the array-typed-struct-MEMBER counterpart
            // of the two shapes already here, checked purely structurally
            // (this call site's own static types), matching this whole
            // function's own "no per-caller precomputed state" discipline.
            // Reuses `memberTypes`/`arraySizeOf` exactly as
            // `pointerStructArrayIndexOperand` does for the SAME shape's
            // single-function eligibility -- this is its cross-function
            // counterpart. The ARGUMENT expression itself already
            // translates correctly regardless of this check (`callExpr`'s
            // own `<operator>.addressOf` dispatch, extended the same
            // push): all this widens is whether `fn`'s OWN parameter may
            // be TRUSTED, for its whole body, to be `Val.iref`.
            asField(r).exists { case (base, f) =>
              fieldReceiverAggregateType(staticTypeOf(base)).flatMap(structTypeDeclOf).exists { td =>
                memberTypes.get((stripDuplicateSuffix(bareType(td.fullName)), f))
                  .exists(mty => arraySizeOf(mty, c.method.filename).isDefined)
              }
            }
          } ||
          asField(x).exists { case (r, _) =>
            fieldReceiverAggregateType(staticTypeOf(r)).exists(structTypeDeclOf(_).isDefined)
          } ||
          // `010-reach-90pct-hole-free` US3: `&n`, a plain scalar local
          // or parameter -- see `scalarAddressOfEligible`'s own doc
          // comment for the full soundness argument and why this is
          // checked structurally here rather than reusing `boxableName`.
          scalarAddressOfEligible(x)
        case _ => false
      }
    // `009-reduce-remaining-holes-4`: a BARE array-decay pass -- `foo(arr)`, no
    // `&` at all -- is semantically `&arr[0]`, exactly as safe as the explicit
    // form just above, when `arr`'s own static type is array-shaped
    // (`irefArrayEligible`, the SAME check). Restricted to a genuine LOCAL
    // array by construction, not merely by convention: a C array PARAMETER
    // always decays to a plain pointer type at its own declaration, so its
    // static type never retains bracket syntax for `irefArrayEligible` to
    // match in the first place -- a bare parameter reaching here always fails
    // this check and correctly falls through to `case _ => false` below,
    // unaffected. Confirmed live: `sqlite3ClearStatTables`'s own
    // `sqlite3_snprintf(sizeof(zTab), zTab, ...)` -- `zTab` a genuine
    // `char zTab[24]` local, passed bare to an in-program callee.
    case bare @ (_: Identifier | _: MethodParameterIn) =>
      irefArrayEligible(bare, c.method.filename)
    case _ => false
  }

  def closedIrefOutParam(fn: Method, paramIndex: Int): Boolean =
    if (takenAsValueFns.contains(fn.fullName)) false
    else {
      val callSites = allCalls.filter(c => callName(c) == fn.fullName)
      callSites.nonEmpty && callSites.forall { c =>
        kidsOf(c).find(aidx(_) == paramIndex).exists(arg => irefCallArgStructurallyOk(c, arg))
      }
    }

  /** `010-reach-90pct-hole-free`: the WHOLE-PROGRAM counterpart to
    * `closedIrefOutParam` -- accepts a call-site argument that is EITHER the
    * same structural shape `closedIrefOutParam` already trusts, OR a bare
    * identifier/parameter that is itself a member of the CALLING method's own
    * `ptrIrefNames` set (`irefNamesByMethod`, populated by PRIOR whole-program
    * `emit` passes -- see the driver's own "priming rounds" at the bottom of
    * this file for why more than one pass exists at all).
    *
    * Confirmed live as the single largest sub-cause (~45% of a 110-case live
    * sample) `closedIrefOutParam` itself was missing: `btreeParseCellPtr`'s
    * own `u8 *pCell` parameter is called from many sites passing a plain
    * LOCAL VARIABLE (already `ptrIrefNames`-tracked in ITS OWN function, not
    * a literal `&expr`) -- `closedIrefOutParam`'s call-site check has no case
    * for "the argument is a NAME, not an address-of expression, but that name
    * is already known safe" at all, so it always failed this shape
    * regardless of how many call sites there were.
    *
    * Depends on `irefNamesByMethod`, which is populated as a SIDE EFFECT of
    * running `emit` -- so this can only see what a PRIOR pass over the whole
    * program already established, never the CURRENT pass's own in-progress
    * results (this file's `var`s are per-method, reset before each `emit`
    * call, so there is no "this pass so far" state to read mid-pass even in
    * principle). This is why the driver runs multiple whole-program PASSES
    * rather than expecting one pass to converge: `irefNamesByMethod` only
    * grows monotonically across passes (a wider `paramTracked` seed can only
    * ADD names to a method's own `ptrIrefNames`, never remove any -- the
    * classifier's disqualification set depends solely on that method's OWN
    * assignment shapes, never on the seed), so repeated passes converge
    * toward -- and, within the bounded round count, effectively reach -- the
    * same fixed point a single whole-program analysis would compute, without
    * this file needing to restructure `emit`'s own per-method computation
    * into two separate phases (a much larger, riskier change attempted and
    * rejected in favor of this simpler repeated-pass scheme instead). */
  /** `010-reach-90pct-hole-free`: the per-CALL-SITE check `wideClosedIrefParam`
    * needs -- factored out so `closedIrefOutParamViaVtableTransitive` (the
    * vtable-dispatch counterpart, just below `closedOutParamViaVtableTransitive`)
    * can reuse the IDENTICAL "structurally safe, OR a name already tracked in
    * the calling method" question for an indirect call site too, rather than a
    * second, driftable copy. */
  def irefArgWideOk(c: Call, arg: AstNode): Boolean =
    irefCallArgStructurallyOk(c, arg) ||
    (arg match {
      case i: Identifier =>
        irefNamesByMethod.getOrElse(i.method.fullName, Set.empty).contains(localName(i.name))
      case p: MethodParameterIn =>
        irefNamesByMethod.getOrElse(p.method.fullName, Set.empty).contains(localName(p.name))
      case _ => false
    })

  def wideClosedIrefParam(fn: Method, paramIndex: Int): Boolean =
    if (takenAsValueFns.contains(fn.fullName)) false
    else {
      val callSites = allCalls.filter(c => callName(c) == fn.fullName)
      callSites.nonEmpty && callSites.forall { c =>
        kidsOf(c).find(aidx(_) == paramIndex).exists(arg => irefArgWideOk(c, arg))
      }
    }

  /** `009-reduce-remaining-holes-4` US4: `closedOutParamsTransitive`'s own
    * parameter-forwarding fixed point, applied to `closedIrefOutParam`'s INTERIOR-
    * pointer base case instead of `closedOutParam`'s whole-object one -- the same
    * "a parameter receiving an already-safe pointer VALUE, forwarded unchanged, is
    * just as safe as receiving it fresh" argument, since `p`'s own binding is the
    * identical `Val.iref` at every hop regardless of how many forwarding calls it
    * passed through. See `closedOutParamsTransitive`'s own doc comment for the full
    * argument and the fixed-point's shape -- this is that same structure verbatim,
    * with only the base-case predicate swapped. */
  lazy val closedIrefOutParamsTransitive: Set[(String, Int)] = {
    sealed trait ArgShape
    case object Ok extends ArgShape
    case object Bad extends ArgShape
    case class Fwd(callerFn: String, callerIdx: Int) extends ArgShape

    def classify(rawArg: AstNode): ArgShape = unwrapCastLayers(rawArg) match {
      case addr: Call if callName(addr) == "<operator>.addressOf" =>
        kidsOf(addr) match {
          case List(x) =>
            val declFile = addr.file.name.headOption.getOrElse("")
            val ok = asIndex(x).exists { case (r, _) => irefArrayEligible(r, declFile) } ||
                     asField(x).exists { case (r, _) =>
                       fieldReceiverAggregateType(staticTypeOf(r)).exists(structTypeDeclOf(_).isDefined)
                     } ||
                     scalarAddressOfEligible(x)
            if (ok) Ok else Bad
          case _ => Bad
        }
      // `009-reduce-remaining-holes-4`: a BARE array-decay pass, checked BEFORE the
      // generic `Identifier`/`MethodParameterIn` forwarding cases below -- see
      // `closedIrefOutParam`'s own matching case for the full reasoning (a C array
      // PARAMETER always decays to a plain pointer at its own declaration, so this
      // can only ever fire for a genuine local array, never intercept a real
      // forwarded parameter).
      case bare @ (_: Identifier | _: MethodParameterIn)
          if irefArrayEligible(bare, bare.file.name.headOption.getOrElse("")) => Ok
      case i: Identifier =>
        i.method.parameter.l.find(_.name == i.name) match {
          case Some(p) => Fwd(p.method.fullName, p.index)
          case None    => Bad
        }
      case p: MethodParameterIn => Fwd(p.method.fullName, p.index)
      case _ => Bad
    }

    val callsByCallee: Map[String, List[Call]] = allCalls.groupBy(callName)
    val candidates: List[(String, Int)] =
      methodByName.values.filterNot(m => takenAsValueFns.contains(m.fullName))
        .filter(m => callsByCallee.contains(m.fullName))
        .flatMap(m => m.parameter.l.map(p => (m.fullName, p.index))).toList

    val shapesByPair: Map[(String, Int), List[ArgShape]] =
      candidates.map { case (fn, idx) =>
        val sites = callsByCallee.getOrElse(fn, Nil)
        (fn, idx) -> sites.map(c => kidsOf(c).find(aidx(_) == idx).map(classify).getOrElse(Bad))
      }.toMap

    var closed  = Set.empty[(String, Int)]
    var changed = true
    var round   = 0
    while (changed && round < 8) {
      changed = false
      round += 1
      for ((key, shapes) <- shapesByPair if shapes.nonEmpty && !closed.contains(key)) {
        // Same self-recursion generalization as `closedOutParamsTransitive` above,
        // applied to the iref world -- see that copy's own doc comment for the
        // full reasoning (a self-`Fwd` can never bootstrap through plain set
        // membership, and trusting it is sound exactly when some OTHER,
        // independent call site establishes the actual base case).
        val hasIndependentSite = shapes.exists {
          case Fwd(cfn, ci) => (cfn, ci) != key
          case _            => true
        }
        val ok = hasIndependentSite && shapes.forall {
          case Ok                               => true
          case Bad                              => false
          case Fwd(cfn, ci) if (cfn, ci) == key => true
          case Fwd(cfn, ci)                     => closed.contains((cfn, ci))
        }
        if (ok) { closed += key; changed = true }
      }
    }
    closed
  }

  /** `004-function-pointer-tracking`: the name of the variable a `pointerCall`'s
    * callee (the child at `argumentIndex == -1`) reads, if it is one of the two
    * shapes confirmed against the CPG (research.md §4) -- a bare
    * `Identifier`/`MethodParameterIn` (implicit call syntax, `op(...)`), or an
    * `<operator>.indirection` wrapping one (explicit-dereference syntax,
    * `(*op)(...)`) -- unwrapping exactly the one optional indirection layer, no more.
    * `None` for anything else (a struct-field/array-element callee, or any other
    * shape), which is exactly the set of calls that must stay the existing hole. */
  def pointerCallCalleeVar(c: Call): Option[String] = {
    def nameOf(n: AstNode): Option[String] = n match {
      case i: Identifier        => Some(localName(i.name))
      case p: MethodParameterIn => Some(p.name)
      case _                    => None
    }
    kidsOf(c).find(aidx(_) == -1).flatMap {
      case ind: Call if callName(ind) == "<operator>.indirection" =>
        kidsOf(ind) match { case List(n) => nameOf(n); case _ => None }
      case n => nameOf(n)
    }
  }

  /** `009-reduce-remaining-holes-4`: sees through any number of wrapping
    * `<operator>.cast` layers before a `pointerCall`'s callee is classified --
    * `os_unix.c`'s own dominant remaining `pointerCall` shape (confirmed live:
    * every one of 40 solo-blocked functions, `robust_open`/`unixSync`/the whole
    * `ts_*` family), where EVERY syscall wrapper is a zero-parameter macro
    * (`#define osOpen ((int(*)(const char*,int,int))aSyscall[0].pCurrent)`) whose
    * expansion -- correctly reconstructed by `unwrapMacro` -- is a CAST of a
    * struct-field-on-array-element to a function-pointer type, not a bare field
    * access. Without unwrapping this, `pointerCallCalleeField`/
    * `pointerCallFieldDynamic` never even look at the field access underneath,
    * since their own top-level match requires the callee to BE one directly. */
  def stripCastsForPointerCall(n: AstNode): AstNode = n match {
    case cst: Call if callName(cst) == "<operator>.cast" && kidsOf(cst).size == 2 =>
      stripCastsForPointerCall(kidsOf(cst)(1))
    case other => other
  }

  /** The `(ownerType, fieldName)` a `pointerCall`'s callee reads, when it is a
    * field access (`p->f(...)`/`p.f(...)`) whose receiver's static type Joern
    * actually resolved -- `pointerCallCalleeVar`'s own struct-field exclusion,
    * given a name here instead of staying unconditionally `None`, so
    * `fieldFnTargets` can be tried as a second, independent resolution path.
    * `None` when the receiver's type is Joern's own `ANY` (or otherwise
    * unresolved): there is no owner type to look a target up against, and this
    * must stay a hole exactly as it already does today. */
  def pointerCallCalleeField(c: Call): Option[(String, String)] =
    kidsOf(c).find(aidx(_) == -1).map(stripCastsForPointerCall).flatMap {
      case fa: Call if fieldOps.contains(callName(fa)) =>
        asField(fa).flatMap { case (recv, field) =>
          val owner = stripDuplicateSuffix(
            bareType(staticTypeOf(recv)).reverse.dropWhile(_ == '*').reverse)
          if (owner.nonEmpty && owner != "ANY") Some((owner, field)) else None
        }
      case _ => None
    }

  /** `009-reduce-remaining-holes-4`: `p->pModule->xOpen(args)` -- a `pointerCall`
    * whose callee is a struct FIELD, this label's own dominant real shape
    * (measured, an earlier session: ~80% of all sites) -- dispatched
    * DYNAMICALLY, reusing the EXACT mechanism `<operator>.call`'s own
    * variable-fallback already relies on in `Semantics.lean`: `ctx.resolve f`
    * fails for a name that names no real function, and `ρ.get f` then finds
    * whatever `Val.fn` is ACTUALLY bound to it. Reads the field ONCE into a
    * fresh temp (`freshExprVTemp`), then dispatches through the temp exactly
    * as an ordinary function-pointer-variable call already would -- NO NEW
    * `Expr`/`Val` CONSTRUCTOR, no `Semantics.lean`/`FuelMono.lean` change at
    * all, because the temp assignment plus a same-name `Expr.call` is already
    * a legal Core program, not a new primitive.
    *
    * Verified against the real Lean interpreter this session (not merely
    * reasoned about): a standalone fixture built a `Module` heap object whose
    * `xOpen` field held `Val.fn "add"`, a `Vtab` object whose `pModule` field
    * pointed at it, and ran `tmp := p.pModule.xOpen; tmp(3, 4)` through
    * `runFunc`'s own real evaluator -- `EResult.val (Val.int 7)`, exactly
    * `add(3, 4)`, confirming the field's OWN function value is what actually
    * gets invoked, not a guess.
    *
    * Returns the prelude (the receiver's own, plus the new temp assignment)
    * and the resulting call expression, so this can only be used from a
    * PRELUDE-AWARE caller (`exprV`) -- there is a genuine statement here that
    * plain `expr` has nowhere to put. */
  def pointerCallFieldDynamic(c: Call, realArgs: List[AstNode]): Option[(List[ujson.Obj], ujson.Obj)] =
    kidsOf(c).find(aidx(_) == -1).map(stripCastsForPointerCall).collect {
      case fa: Call if fieldOps.contains(callName(fa)) => fa
    }.flatMap { fa =>
      asField(fa).map { case (recv, field) =>
        val (recvPrelude, recvExpr) = exprV(recv)
        val tmp = freshExprVTemp()
        val fieldRead  = ujson.Obj("k" -> "field", "a" -> recvExpr, "f" -> field)
        val assignTmp  = ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> fieldRead)
        (recvPrelude :+ assignTmp, ujson.Obj("k" -> "call", "f" -> tmp, "args" -> exprs(realArgs)))
      }
    }

  /** `009-reduce-remaining-holes-4`: `fn`'s own mangled full name -> every
    * `(ownerType, fieldName)` a whole-program scan of `<operator>.assignment`
    * calls found it positionally assigned into, via `structFieldOrder`
    * zipped against an `<operator>.arrayInitializer` RHS (SQLite's own
    * shape for `static sqlite3_module fooModule = { 0, fooCreate, ...
    * fooOpen, ... };`). Ordinary function-pointer field assignment
    * (`p->f = someFn;`) is `fieldFnTargets`'s job, not this one -- that scan
    * requires whole-program agreement on a SINGLE target per field, which a
    * genuinely polymorphic method table (many modules, each assigning a
    * DIFFERENT function to the very same field name) never satisfies. This
    * scan needs no such agreement: it records every (owner, field) any
    * function is ever placed at, and `closedOutParamViaVtableTransitive`
    * below judges safety from the call sites, not from uniqueness of the
    * assignment. */
  lazy val vtableFieldsOf: Map[String, Set[(String, String)]] = {
    val out = scala.collection.mutable.Map[String, Set[(String, String)]]().withDefaultValue(Set.empty)
    val assigns = allCalls.filter(c => callName(c) == "<operator>.assignment")
    def targetFn(n: AstNode): Option[String] = n match {
      case mr: MethodRef => Some(mr.methodFullName)
      case addr: Call if callName(addr) == "<operator>.addressOf" =>
        kidsOf(addr) match { case List(mr: MethodRef) => Some(mr.methodFullName); case _ => None }
      case _ => None
    }
    for (a <- assigns) {
      kidsOf(a) match {
        case List(lhs, rhs: Call) if callName(rhs) == "<operator>.arrayInitializer" =>
          val owner = stripDuplicateSuffix(bareType(staticTypeOf(lhs)))
          if (owner.nonEmpty && owner != "ANY" && !isPointerType(owner)) {
            structTypeDeclOf(owner).flatMap(structFieldOrder).foreach { fields =>
              fields.zip(kidsOf(rhs)).foreach { case (fieldName, child) =>
                targetFn(child).filter(methodByName.contains).foreach { rawFn =>
                  val nm = mangledFullName(rawFn)
                  out(nm) = out(nm) + ((owner, fieldName))
                }
              }
            }
          }
        // `010-reach-90pct-hole-free`: a PLAIN (non-array-literal) function-
        // pointer FIELD assignment -- `pPage->xCellSize = cellSizePtrTableLeaf;`,
        // the ordinary-assignment-SYNTAX counterpart of the array-initializer
        // case just above, sharing THIS map's own multi-value tolerance (unlike
        // `fieldFnTargets`, which requires every assignment to agree on ONE
        // function and would reject this outright). Confirmed live as a real,
        // load-bearing gap, not a hypothetical one: `MemPage.xCellSize` is
        // assigned FOUR different functions depending on the page's own leaf/
        // intKey flags at init time (`cellSizePtrTableLeaf`/`cellSizePtrIdxLeaf`/
        // `cellSizePtr`/`cellSizePtrNoPayload`) -- disqualifying it from
        // `fieldFnTargets`'s single-target scan, but landing in NEITHER map
        // before this case existed, since this assignment SYNTAX (plain, not a
        // literal table) was only ever scanned by the single-target-only one.
        // `cellSizePtr`/`cellSizePtrTableLeaf`/... were wrongly treated as
        // "address genuinely taken, therefore unconditionally unclosable"
        // (`takenAsValueFns`) rather than "assigned to a SMALL, KNOWN, closed
        // set of call sites this program's own source fully determines" --
        // the same distinction `pointerCallCalleeVar`'s own single-function
        // resolution already draws for a LOCAL variable, generalized here to a
        // struct FIELD with more than one possible value. No new eligibility
        // logic: `targetFn` (just above) already recognizes a bare function
        // name OR `&function` as a genuine function reference, and `asField`
        // is the same receiver/field extraction `pointerCallCalleeField` (the
        // matching CALL-SITE side of this mechanism) already relies on.
        case List(lhs, rhs) if targetFn(rhs).isDefined =>
          asField(lhs).foreach { case (recv, field) =>
            val owner = stripDuplicateSuffix(
              bareType(staticTypeOf(recv)).reverse.dropWhile(_ == '*').reverse)
            if (owner.nonEmpty && owner != "ANY") {
              targetFn(rhs).filter(methodByName.contains).foreach { rawFn =>
                val nm = mangledFullName(rawFn)
                out(nm) = out(nm) + ((owner, field))
              }
            }
          }
        case _ =>
      }
    }
    out.toMap
  }

  /** `009-reduce-remaining-holes-4`: `closedOutParam`'s own "every call site
    * passes `&local`" precondition, extended to VIRTUAL DISPATCH -- a
    * function whose ONLY callers reach it indirectly through a shared
    * method-table field (`sqlite3_module.xOpen`, ...), never by its own
    * name. `closedOutParam` requires `allCalls.filter(_.methodFullName ==
    * fn.fullName)` to be non-empty -- for one of these it always is EMPTY
    * (every real call site is a `<operator>.pointerCall` reading the field,
    * not a direct call to this specific implementation), so `closedOutParam`
    * can never prove one closed no matter how safe its callers actually are.
    * Confirmed live: dozens of `assign:lhs:indirection`'s single-blocking-
    * label functions are exactly this shape (`statOpen`, `echoRowid`,
    * `unixFetch`, ...), each with zero direct call sites in the whole
    * program.
    *
    * The soundness argument is different from, but no weaker than,
    * `closedOutParam`'s own: every function assigned into the SAME struct
    * field shares that field's exact C function-pointer TYPE (the compiler
    * enforces this at the assignment), so a dispatch call THROUGH that field
    * is valid evidence for every implementation the field might hold at
    * runtime, not just whichever one this particular translation is
    * currently looking at. If EVERY dispatch call through `(owner, field)`,
    * anywhere in the program, passes a genuine `&local` at this parameter
    * position, `fn`'s own out-parameter is exactly as safe as
    * `closedOutParam`'s base case -- regardless of which implementation is
    * actually invoked at runtime.
    *
    * A function `vtableFieldsOf` cannot place in any known field (an
    * ordinary function, or one assigned only into a struct this cannot
    * text-parse) simply has no entries here and falls through to
    * `closedOutParam`'s existing, correctly negative, answer unchanged.
    *
    * Generalized the same way `closedOutParamsTransitive` generalizes
    * `closedOutParam`: a dispatch call site's argument is not always a fresh
    * `&local` -- confirmed live, `sqlite3OsFileSize`'s own body reads
    * `id->pMethods->xFileSize(id, pSize)`, forwarding its OWN `pSize`
    * parameter unchanged rather than taking a new address. That forward is
    * exactly as safe as a genuine `&local` PROVIDED `sqlite3OsFileSize`'s own
    * parameter is itself already known closed -- by the ordinary, direct-call
    * route (`closedOutParam`/`closedOutParamsTransitive`), since
    * `sqlite3OsFileSize` is called by name like any other function, not
    * itself a vtable target. `classify`/the bounded fixed point below mirror
    * `closedOutParamsTransitive` verbatim, with two differences: call sites
    * come from `vtableFieldsOf`'s dispatch fields instead of a direct-name
    * lookup, and a `Fwd` resolves against `closedOutParamsTransitive`/
    * `closedOutParam` (the direct-call world) OR this same set (chained
    * vtable forwarding), not `closedOutParamsTransitive` alone -- the two
    * closure worlds meet exactly at a `Fwd` edge, never merged into one
    * fixed point, so neither one's own termination bound is disturbed by the
    * other. */
  lazy val closedOutParamViaVtableTransitive: Set[(String, Int)] = {
    sealed trait ArgShape
    case object Ok extends ArgShape
    case object Bad extends ArgShape
    case object NullLit extends ArgShape
    case class Fwd(callerFn: String, callerIdx: Int) extends ArgShape

    def classify(rawArg: AstNode): ArgShape = unwrapCastLayers(rawArg) match {
      case addr: Call if callName(addr) == "<operator>.addressOf" =>
        kidsOf(addr) match {
          case List(n) if addrShape(n) == "local" =>
            val ty = staticTypeOf(n)
            if (!isClassType(ty) && addrKind(ty) != "unknown-type") Ok else Bad
          case _ => Bad
        }
      case n if isNullPointerLiteral(n) => NullLit
      case i: Identifier =>
        i.method.parameter.l.find(_.name == i.name) match {
          case Some(p) => Fwd(p.method.fullName, p.index)
          case None    => Bad
        }
      case p: MethodParameterIn => Fwd(p.method.fullName, p.index)
      case _ => Bad
    }

    val pcalls = allCalls.filter(c => callName(c) == "<operator>.pointerCall")
    val callsByField: Map[(String, String), List[Call]] =
      pcalls.flatMap(c => pointerCallCalleeField(c).map(_ -> c)).groupBy(_._1).view.mapValues(_.map(_._2)).toMap

    val candidates: List[(String, Int)] =
      vtableFieldsOf.keys.toList.flatMap { fn =>
        methodByName.get(fn).toList.flatMap(m => m.parameter.l.map(p => (fn, p.index)))
      }

    val shapesByPair: Map[(String, Int), List[ArgShape]] =
      candidates.map { case (fn, idx) =>
        val fields = vtableFieldsOf.getOrElse(fn, Set.empty)
        val sites  = fields.toList.flatMap(f => callsByField.getOrElse(f, Nil))
        (fn, idx) -> sites.map(c => kidsOf(c).find(aidx(_) == idx).map(classify).getOrElse(Bad))
      }.toMap

    val nullGuarded: Map[(String, Int), Boolean] =
      shapesByPair.collect {
        case ((fn, idx), shapes) if shapes.exists { case NullLit => true; case _ => false } =>
          val guarded = methodByName.get(fn).flatMap(_.parameter.find(_.index == idx))
            .exists(p => calleeNullGuardsParam(methodByName(fn), p.name))
          (fn, idx) -> guarded
      }

    def directlyClosed(fn: String, idx: Int): Boolean =
      closedOutParamsTransitive.contains((fn, idx)) ||
      methodByName.get(fn).exists(m => closedOutParam(m, idx))

    var closed  = Set.empty[(String, Int)]
    var changed = true
    var round   = 0
    while (changed && round < 8) {
      changed = false
      round += 1
      for ((key, shapes) <- shapesByPair if shapes.nonEmpty && !closed.contains(key)) {
        // Same self-recursion generalization as `closedOutParamsTransitive`'s own
        // copy -- see its doc comment for the full reasoning. Here a self-`Fwd`
        // is checked BEFORE `directlyClosed` for the same pair, since neither
        // `closed` nor the direct-call world can ever independently prove a
        // PURELY self-referential vtable-dispatch parameter closed.
        val hasIndependentSite = shapes.exists {
          case Fwd(cfn, ci) => (cfn, ci) != key
          case _            => true
        }
        val ok = hasIndependentSite && shapes.forall {
          case Ok                               => true
          case Bad                              => false
          case NullLit                          => nullGuarded.getOrElse(key, false)
          case Fwd(cfn, ci) if (cfn, ci) == key => true
          case Fwd(cfn, ci)                     => closed.contains((cfn, ci)) || directlyClosed(cfn, ci)
        }
        if (ok) { closed += key; changed = true }
      }
    }
    closed
  }

  /** `010-reach-90pct-hole-free`: `closedOutParamViaVtableTransitive`'s own
    * vtable-dispatch reasoning (see its own doc comment for the full argument),
    * applied to `closedIrefOutParam`'s INTERIOR-POINTER base case instead of
    * `closedOutParam`'s whole-object one -- the vtable-side counterpart of
    * `closedIrefOutParamsTransitive`'s own relationship to
    * `closedOutParamsTransitive`, mirroring the SAME structure with two
    * differences: call sites come from `vtableFieldsOf`'s dispatch fields
    * (an INDIRECT call through a struct field, not a direct name), and the
    * per-site shape check is `irefArgWideOk` (structurally safe OR a name
    * already tracked in the calling method) instead of a plain structural-only
    * test, so this ALSO benefits from `wideClosedIrefParam`'s own cross-
    * function forwarding capability, not just the narrower one.
    *
    * Confirmed live as a real, load-bearing gap this closes: `cellSizePtr`'s
    * own `u8 *pCell` parameter -- assigned to `MemPage.xCellSize` alongside
    * `cellSizePtrTableLeaf`/`cellSizePtrIdxLeaf`/`cellSizePtrNoPayload` (four
    * different functions depending on the page's own leaf/intKey flags),
    * dispatched ONLY via `pPage->xCellSize(pPage, ...)` -- was previously
    * excluded from EVERY closure proof outright by `takenAsValueFns`'s own
    * blanket "address genuinely taken, therefore unconditionally unclosable"
    * guard, even though its own call sites (`pPage->xCellSize(pPage,
    * findCell(pPage, iCell))`, `pPage->xCellSize(pPage, &data[pc])`, ...) are
    * fully visible, ordinary expressions in the SAME analyzed source -- no
    * information genuinely outside the analyzed program, unlike a real
    * external caller of a public API entry point. */
  // `010-reach-90pct-hole-free`: a `def` (recomputed explicitly once per
  // whole-program `emit` pass by the driver), NOT a `lazy val` -- unlike
  // EVERY other whole-program closure fixed point in this file, this ONE
  // depends on `irefArgWideOk`, and therefore on `irefNamesByMethod`, which
  // only fills in AS the priming passes run. A `lazy val` here would compute
  // ONCE, on first access (before ANY pass has populated
  // `irefNamesByMethod` at all), and then never again -- CACHING that empty
  // snapshot forever regardless of how much `irefNamesByMethod` fills in on
  // later passes. Confirmed live as the actual reason this mechanism first
  // measured ZERO effect despite `vtableFieldsOf` itself correctly resolving
  // `cellSizePtr -> {(MemPage, xCellSize)}`: every `irefArgWideOk` check
  // reported `false` because `irefNamesByMethod` was still the EMPTY map the
  // lazy val had captured at its own first, premature evaluation.
  def computeClosedIrefOutParamViaVtableTransitive(): Set[(String, Int)] = {
    sealed trait ArgShape
    case object Ok extends ArgShape
    case object Bad extends ArgShape
    case class Fwd(callerFn: String, callerIdx: Int) extends ArgShape

    def classify(c: Call, rawArg: AstNode): ArgShape = unwrapCastLayers(rawArg) match {
      case i: Identifier =>
        i.method.parameter.l.find(_.name == i.name) match {
          case Some(p) => Fwd(p.method.fullName, p.index)
          case None    => if (irefArgWideOk(c, rawArg)) Ok else Bad
        }
      case p: MethodParameterIn => Fwd(p.method.fullName, p.index)
      case _ => if (irefArgWideOk(c, rawArg)) Ok else Bad
    }

    val pcalls = allCalls.filter(c => callName(c) == "<operator>.pointerCall")
    val callsByField: Map[(String, String), List[Call]] =
      pcalls.flatMap(c => pointerCallCalleeField(c).map(_ -> c)).groupBy(_._1).view.mapValues(_.map(_._2)).toMap

    // Every `fn` here is, by construction, a member of `vtableFieldsOf.keys` --
    // i.e. its address WAS genuinely taken (that is how it got there at all).
    // No `takenAsValueFns` filter is needed (or correct): that guard exists to
    // stop trusting a DIRECT-name call site once a function might ALSO be
    // reached indirectly, which is exactly the reachability THIS mechanism
    // proves safe on its own terms instead, via the indirect sites themselves.
    val candidates: List[(String, Int)] =
      vtableFieldsOf.keys.toList
        .flatMap { fn => methodByName.get(fn).toList.flatMap(m => m.parameter.l.map(p => (fn, p.index))) }

    val shapesByPair: Map[(String, Int), List[ArgShape]] =
      candidates.map { case (fn, idx) =>
        val fields = vtableFieldsOf.getOrElse(fn, Set.empty)
        val sites  = fields.toList.flatMap(f => callsByField.getOrElse(f, Nil))
        (fn, idx) -> sites.flatMap(c => kidsOf(c).find(aidx(_) == idx).map(arg => classify(c, arg)))
      }.toMap

    def directlyClosed(fn: String, idx: Int): Boolean =
      closedIrefOutParamsTransitive.contains((fn, idx)) ||
      methodByName.get(fn).exists(m => closedIrefOutParam(m, idx) || wideClosedIrefParam(m, idx))

    var closed  = Set.empty[(String, Int)]
    var changed = true
    var round   = 0
    while (changed && round < 8) {
      changed = false
      round += 1
      for ((key, shapes) <- shapesByPair if shapes.nonEmpty && !closed.contains(key)) {
        val hasIndependentSite = shapes.exists {
          case Fwd(cfn, ci) => (cfn, ci) != key
          case _            => true
        }
        val ok = hasIndependentSite && shapes.forall {
          case Ok                               => true
          case Bad                              => false
          case Fwd(cfn, ci) if (cfn, ci) == key => true
          case Fwd(cfn, ci)                     => closed.contains((cfn, ci)) || directlyClosed(cfn, ci)
        }
        if (ok) { closed += key; changed = true }
      }
    }
    closed
  }

  /** `Expr.name nm` -- the box's own reference, e.g. what `&x` evaluates to once `x`
    * is boxed, or what a boxed local's declared-type-preserving reference looks like. */
  def boxRef(nm: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> nm)

  /** `Expr.field (Expr.name nm) "v"` -- a read of a boxed local/parameter's one
    * field, i.e. the value it stands for everywhere it is read as a plain name. */
  def boxField(nm: String): ujson.Obj = ujson.Obj("k" -> "field", "a" -> boxRef(nm), "f" -> "v")

  /** `import p.q` / `from <prefix> import <name>`.
    *
    * The Python frontend emits this as a call named `import` with two synthetic literals
    * — the (possibly dot-prefixed, possibly empty) package prefix and the imported name —
    * wrapped in an assignment that binds the resulting value. Those literals are unquoted
    * source fragments, not values, so translating them as expressions produced
    * `lit:unquoted` holes that said nothing about what the statement actually was.
    *
    * What the *statement* means is a binding, and sometimes the bound value is one we
    * already have: `from ._cached import _wrapper` names a function of this program, and
    * `from . import LRUCache` names a class of it. Those become the same `fnref`/`closure`
    * a direct reference would, so the binding is real and cross-module names resolve.
    *
    * What we refuse to invent is a **module object**. `import functools` binds a module,
    * and Core has no module value — `Val.fn` is a function or a class, so pointing a name
    * at `fnref "functools"` would claim `functools.reduce` is an attribute of a function.
    * That is the `fnref`-for-a-capturing-class mistake again, so it stays a hole; only the
    * label improves, from "an unquoted literal" to "a module value we cannot represent".
    *
    * Resolution is lexical and purely syntactic: leading dots count package levels up from
    * the importing file's directory, and the remainder is a path. No sys.path search, no
    * guessing — if the target is not a method or class of the analysed program, we say so. */
  /** Does a proper, non-empty prefix of `path` name a module of this program?
    *
    * This is the evidence that separates the two things `import:unresolved` used to
    * conflate. `os`, `yaml`, `jinja2.nativetypes` have no such prefix: they are simply
    * not in this CPG, and no amount of resolver work will find them. `from
    * ansible.module_utils.common.foo import bar`, where `module_utils/common` *is* in the
    * CPG and `foo.py` is not, is a different situation with a different remedy.
    *
    * The label says only what was measured — a prefix is in the CPG — and not "this is
    * first-party", because it demonstrably is not always: 82 of Ansible's 116 are `from
    * collections.abc import ...`, and they land here because Ansible ships its own
    * `collections/` package. That is the same-name ambiguity `moduleAtTolerant` warns
    * about, surfacing as a measurement instead of as a wrong translation. */
  def prefixInCpg(path: String): Boolean = {
    val segs = path.split('/').filter(_.nonEmpty).toList
    (1 until segs.length).exists(i => moduleAtTolerant(segs.take(i).mkString("/")).isDefined)
  }

  /** A module this CPG does not contain, named by *why* we do not have it.
    *
    * `__future__` is not a module in the ordinary sense and is handled first. A
    * `from __future__ import annotations` is a COMPILER DIRECTIVE: it changes how the
    * *compiler* treats the source and binds a `_Feature` object nobody reads. Its runtime
    * effect on the translated program is nothing, so `Lit.unit` is the exact value, not an
    * approximation -- the same argument as eliding an uncontended lock in a sequential
    * semantics. 518 of Ansible's 2,400 absent-module holes are this one import, and each
    * of them was making a module initialiser unanalysable for a directive that does not
    * execute.
    *
    * Deliberately only `__future__`. Every other absent module is a real value the program
    * may read, and inventing one would be the mistranslation this label exists to prevent. */
  def absentModule(path: String, relative: Boolean): ujson.Obj =
    if (path.split('/').lastOption.contains("__future__") ||
        path.split('/').headOption.contains("__future__"))
                                   ujson.Obj("k" -> "unit")
    /* An absent module is bound to an OPAQUE MARKER, not to a hole.
     *
     * A hole here is a hole in the VALUE, and `execStmt` stops at it -- so one
     * `import time` aborted the whole module initialiser, and every `class` statement
     * after it never ran. In cachetools that left `Cache`, `LRUCache` and every other
     * class unbound in globals, which is why all six subclass constructors reported
     * `mcall:__init__:non-object`: the receiver was not a class value, it was nothing.
     *
     * The name IS bound in Python, to a module object we cannot model. Binding it to an
     * opaque value says exactly that: the binding exists, and every USE of it -- an
     * attribute read, a call -- holes LOCALLY, which is the same information the old hole
     * carried, delivered without destroying the rest of the file. The marker is a name no
     * source language can produce, so it can never be confused with a real function. */
    else if (relative)             externalModule(path, "relative")
    else if (prefixInCpg(path))    externalModule(path, "prefix-in-cpg")
    else                           externalModule(path, "external")

  def externalModule(path: String, why: String): ujson.Obj =
    ujson.Obj("k" -> "fnref", "v" -> s"<absent:$why>$path")

  /** A resolved module, as a value — but only if it is a Python module with an object.
    * A `<global>` C file scope is not a value and must not be handed out as one. */
  def resolvedModule(mod: String): Option[ujson.Obj] =
    if (pyModuleFullNames.contains(mod)) Some(moduleRef(mod)) else None

  /** `import p.q` / `from <prefix> import <name>`, translated to the value it binds.
    *
    * `aliased` is `import x.y as z` / `from p import x as z`. It matters for exactly one
    * case: plain `import a.b.c` binds the **top** package `a`, whereas `import a.b.c as z`
    * binds `a.b.c` itself. Getting that backwards would bind the wrong module. */
  // Import edges `importer -> imported` (full `<file>:<module>` names), recorded by
  // `importValue` during every translation pass. `moduleInits` is ordered by them: the
  // Language Reference (§5.4 Loading) executes a module's code when it is first imported,
  // before the importing module continues, and a module already in `sys.modules` is not
  // executed again (§5.3.1 The module cache). Running initializers in dependency order is
  // the finite, once-each approximation of exactly that; a cycle falls back to name order,
  // which is also what Python does when a cyclic import reads a not-yet-bound name --
  // the read fails.
  lazy val importEdges = collection.mutable.LinkedHashMap.empty[String, collection.mutable.LinkedHashSet[String]]
  def currentModuleFull: String = currentFile + ":<module>"
  def recordImportEdge(target: String): Unit =
    if (target != currentModuleFull && pyModuleFullNames.contains(target))
      importEdges.getOrElseUpdate(currentModuleFull, collection.mutable.LinkedHashSet.empty) += target

  def importValue(prefix: String, name: String, aliased: Boolean): ujson.Obj = {
    val dots = prefix.takeWhile(_ == '.').length
    val rest = prefix.drop(dots)
    if (dots == 0 && rest.isEmpty) {
      val segs = name.split('.').filter(_.nonEmpty).toList
      val path = (if (aliased) segs else segs.take(1)).mkString("/")
      // `import a.b.c` imports every prefix (§7.11), so each is an edge for the order.
      segs.indices.foreach(i => moduleAtTolerant(segs.take(i + 1).mkString("/")).foreach(recordImportEdge))
      moduleAtTolerant(path).flatMap(resolvedModule)
        .getOrElse(absentModule(path, relative = false))
    } else {
      val dir  = currentFile.split('/').dropRight(1).dropRight(math.max(dots - 1, 0)).toList
      val base = if (dots == 0) Nil else dir
      val segs = base ++ rest.split('.').filter(_.nonEmpty).toList
      val path = segs.mkString("/")
      moduleAtTolerant(path) match {
        case None => absentModule(path, relative = dots > 0)
        case Some(mod) =>
          recordImportEdge(mod)
          val target = mod + "." + name
          if (methodByName.contains(target) || classByFullName.contains(target) ||
              moduleAliasesOf(mod).exists(_._1 == name))
            // Import the value bound when the statement runs. A translated
            // declaration can have been rebound by its module or another module.
            ujson.Obj("k" -> "field", "a" -> moduleRef(mod), "f" -> name)
          // `from . import keys` where `keys` is a sibling *module*, not a member. The
          // child is looked for under the module we actually resolved, not under the
          // written path, because the tolerant resolver may have dropped a prefix.
          else moduleAt(if (modulePath(mod).isEmpty) name else modulePath(mod) + "/" + name)
                 .flatMap(resolvedModule)
                 // The module is here and the name is not a function, a class or a
                 // submodule of it: a module-level VARIABLE or a re-export. Language
                 // Reference §7.11: the `from` form "check[s] if the imported module has
                 // an attribute by that name ... otherwise, a reference to that value is
                 // stored in the current namespace" -- a read of the module object's
                 // field at import time, which `bindName` wrote when the module body ran
                 // (§3.2.9: `m.x` is `m.__dict__["x"]`). Absent after that, Core answers
                 // its `module-attr:<name>` hole at the read (CPython: ImportError); a
                 // module without an object (a C file scope) keeps the old label.
                 .getOrElse(
                   if (pyModuleFullNames.contains(mod))
                     ujson.Obj("k" -> "field", "a" -> moduleRef(mod), "f" -> name)
                   else hole("import:member-not-found"))
      }
    }
  }

  /** Is the method currently being translated Python source? f-strings are a Python
    * construct and everything below is gated on this: `<operator>.formatString` is also
    * emitted by other frontends, with other part shapes, and the varargs regression is
    * the standing reminder of what an ungated language-specific helper costs. */
  def pyFile: Boolean = currentFile.toLowerCase.endsWith(".py")

  /** JavaScript and TypeScript, every extension `render_lean.py`'s dialect table sends
    * to `.javascript`. Gates the JS-only lowerings (`throw`, `catch (e)`, `void`, `x!`)
    * for the same reason `pyFile` gates Python's: another frontend can emit the same
    * operator name with another meaning. */
  def jsLikeFile: Boolean =
    List(".js", ".ts", ".tsx", ".jsx", ".mjs", ".cjs").exists(currentFile.toLowerCase.endsWith)

  /** `007-reduce-remaining-holes-2` US4: Go's `switch` does NOT fall through between
    * cases by default (unlike C/C++/Java/JS/TS, which all share `switchStmt`'s
    * fallthrough-by-threading-into-the-next-segment design) -- a `case` implicitly
    * breaks unless the source uses Go's own explicit `fallthrough` statement. Whether
    * Joern's Go frontend normalizes this into the same CPG shape `switchStmt` assumes
    * (an explicit trailing break per case, unless `fallthrough` is used) was not
    * verified this session -- no Go toolchain was available to build a test CPG, and
    * guessing here risks exactly the well-typed-but-silently-wrong translation this
    * project's ledger exists to prevent. So `.go` files keep today's `control:SWITCH`
    * hole, honestly, until this is checked; `switchStmt` is applied everywhere else. */
  def goFile: Boolean = currentFile.toLowerCase.endsWith(".go")
  def javaFile: Boolean = currentFile.toLowerCase.endsWith(".java")
  /** C source and headers (`.c`, `.h`). Gates C-only lowerings whose rule is cited from
    * C11 rather than shared with another frontend. */
  def cFile: Boolean = List(".c", ".h").exists(currentFile.toLowerCase.endsWith)

  /** The Core operator for a binary call. JavaScript equality is the one place the CPG
    * operator name is not enough: `===` and `==` are both `<operator>.equals`, and they
    * are different algorithms (ECMA-262 §7.2.14 IsStrictlyEqual vs §7.2.13
    * IsLooselyEqual). The call's `code` still carries the source spelling. */
  def binopFor(c: Call): String = {
    val o = binops(callName(c))
    if (jsLikeFile && (o == "==" || o == "!=")) {
      val strict = c.code.contains("===") || c.code.contains("!==")
      if (o == "==") (if (strict) "js:===" else "js:==") else (if (strict) "js:!==" else "js:!=")
    } else o
  }

  /** Decode the escapes of a Python (non-raw) string segment, as the lexer does
    * (Lexical analysis § "String and Bytes literals", the escape-sequence table):
    * `\\`, `\'`, `\"`, `\a`, `\b`, `\f`, `\n`, `\r`, `\t`, `\v`, up to three octal
    * digits, `\xhh`, `\uxxxx`, `\Uxxxxxxxx`, and backslash-newline (dropped). A `\N{name}`
    * needs the Unicode database and is `None`; an unrecognised escape "is left in the
    * string unchanged, i.e., the backslash is left in the result", which is also what is
    * done here. */
  def pyDecodeEscapes(raw: String): Option[String] = {
    val out = new StringBuilder
    var i = 0
    def hex(k: Int): Option[Int] =
      if (i + k <= raw.length && raw.substring(i, i + k).forall(c => Character.digit(c, 16) >= 0))
        Some(Integer.parseInt(raw.substring(i, i + k), 16))
      else None
    while (i < raw.length) {
      val c = raw.charAt(i)
      if (c != '\\' || i + 1 >= raw.length) { out.append(c); i += 1 }
      else {
        val e = raw.charAt(i + 1)
        i += 2
        e match {
          case '\\' => out.append('\\')
          case '\'' => out.append('\'')
          case '"'  => out.append('"')
          case 'a'  => out.append('\u0007')
          case 'b'  => out.append('\b')
          case 'f'  => out.append('\f')
          case 'n'  => out.append('\n')
          case 'r'  => out.append('\r')
          case 't'  => out.append('\t')
          case 'v'  => out.append('\u000b')
          case '\n' => ()
          case 'x'  => hex(2) match { case Some(n) => out.append(n.toChar); i += 2; case None => return None }
          case 'u'  => hex(4) match { case Some(n) => out.append(n.toChar); i += 4; case None => return None }
          case 'U'  => hex(8) match { case Some(n) => out.appendAll(Character.toChars(n)); i += 8; case None => return None }
          case 'N'  => return None
          case d if d >= '0' && d <= '7' =>
            var n = d - '0'; var k = 1
            while (k < 3 && i < raw.length && raw.charAt(i) >= '0' && raw.charAt(i) <= '7') {
              n = n * 8 + (raw.charAt(i) - '0'); i += 1; k += 1
            }
            out.append(n.toChar)
          case other => out.append('\\').append(other)
        }
      }
    }
    Some(out.toString)
  }

  /** One `{...}` field of an f-string: `{expr}`, `{expr!c}`, `{expr:spec}` or
    * `{expr!c:spec}` (Lexical analysis § f-strings: `fstring_replacement_field`).
    *
    * The frontend records neither the conversion nor the spec anywhere but the source
    * text — `{command!r}` has a single child whose code is `command` — so both are read
    * off the field's text after the child's own text. Per the Format String Syntax
    * (Library § string): `!s` calls `str()`, `!r` calls `repr()`, `!a` calls `ascii()`,
    * and the conversion happens BEFORE the spec is applied; a field with neither is
    * `format(value, '')`, which is `str(value)` (Built-in Functions § format). So
    * `{x}` is `str(x)`, `{x!r}` is `repr(x)`, `{x:>5}` is `format(x, '>5')` and
    * `{x!r:>5}` is `format(repr(x), '>5')` -- `Stdlib.strBuiltin` implements the three
    * names, and a spec outside its exact subset is a run-time hole `format:spec:<spec>`,
    * never an approximation. `!a` (ASCII escaping of non-ASCII) and the debug specifier
    * `{x=}` are refused here; a spec with a nested field (`{x:{w}}`) too. */
  def fstringField(c: Call): Either[String, ujson.Obj] = {
    val ks = kidsOf(c)
    val inner = c.code.trim.stripPrefix("{").stripSuffix("}").trim
    if (ks.size != 1) Left("shape")
    else {
      val ec = ks.head.code.trim
      if (!inner.startsWith(ec)) Left("shape")
      else {
        val rest = inner.drop(ec.length).trim
        if (rest.startsWith("=")) Left("debug-specifier")
        else {
          val (conv, spec): (Option[Char], Option[String]) =
            if (rest.isEmpty) (None, None)
            else if (rest.startsWith("!") && rest.length >= 2) {
              val cv = rest.charAt(1)
              val after = rest.drop(2)
              if (after.isEmpty) (Some(cv), None)
              else if (after.startsWith(":")) (Some(cv), Some(after.drop(1)))
              else return Left("shape")
            }
            else if (rest.startsWith(":")) (None, Some(rest.drop(1)))
            else return Left("shape")
          if (spec.exists(sp => sp.contains('{') || sp.contains('}'))) Left("nested-spec")
          else conv match {
            case Some(cv) if cv != 'r' && cv != 's' => Left("conversion-" + cv)
            case _ =>
              val base = expr(ks.head)
              val converted = conv match {
                case Some('r') => ujson.Obj("k" -> "call", "f" -> "repr", "args" -> ujson.Arr(base))
                case Some(_)   => ujson.Obj("k" -> "call", "f" -> "str",  "args" -> ujson.Arr(base))
                case None      => base
              }
              spec match {
                case Some(sp) =>
                  Right(ujson.Obj("k" -> "call", "f" -> "format",
                    "args" -> ujson.Arr(converted, ujson.Obj("k" -> "str", "v" -> sp))))
                case None =>
                  if (conv.isDefined) Right(converted)
                  else Right(ujson.Obj("k" -> "call", "f" -> "str", "args" -> ujson.Arr(base)))
              }
          }
        }
      }
    }
  }

  /** An f-string: the concatenation of its literal segments and its fields (Lexical
    * analysis § f-strings). A literal segment's `code` is the raw source, so its escapes
    * are decoded here as the lexer would (`pyDecodeEscapes`) and "any doubled curly
    * braces (`{{` or `}}`) outside replacement fields are replaced with the corresponding
    * single curly brace". The value is `str`-typed `+` over the parts, which is what
    * CPython's `BUILD_STRING` computes; each field is `str`/`repr`/`format` of its value
    * (`fstringField`), so a value Core cannot print is a run-time hole that names its
    * kind (`format:unprintable:<kind>`), not a wrong string. */
  def fstring(kids: List[AstNode]): ujson.Obj = {
    val parts: List[Either[String, ujson.Obj]] = kids.sortBy(_.order).map {
      case l: Literal =>
        pyDecodeEscapes(l.code.replace("{{", "{").replace("}}", "}")) match {
          case Some(text) => Right(ujson.Obj("k" -> "str", "v" -> text))
          case None       => Left("escape")
        }
      case c: Call if callName(c) == "<operator>.formattedValue" => fstringField(c)
      case _ => Left("shape")
    }
    parts.collectFirst { case Left(r) => r } match {
      case Some(r) => hole("op:formatString:" + r)
      case None =>
        parts.collect { case Right(o) => o } match {
          case Nil       => ujson.Obj("k" -> "str", "v" -> "")
          case p :: rest => rest.foldLeft(p)((a, b) =>
                              ujson.Obj("k" -> "binop", "op" -> "+", "a" -> a, "b" -> b))
        }
    }
  }

  /** Kotlin source. Gates the string-template lowering below for the same reason
    * `pyFile` gates f-strings: the frontends share the operator name, not its shape. */
  def kotlinFile: Boolean = List(".kt", ".kts").exists(currentFile.toLowerCase.endsWith)

  /** A template (JS/TS template literal, Kotlin string template) as a left fold of a
    * dialect-specific append operator over its parts, seeded with the first literal
    * segment: `acc op part`, where `op` converts `part` to a string THE WAY THE SOURCE
    * LANGUAGE DOES and appends it to the string `acc` (`Semantics.languageBinop`'s
    * `js:tpl` / `kt:tpl` / `kt:tpl:integral` arms). A literal segment is a `str` part,
    * which every arm appends as itself; an empty one is dropped. The fold evaluates each
    * substitution and converts it before the next is evaluated, which is the order both
    * languages specify (ECMA-262 §13.2.8.6 evaluates `Expression`, then `ToString`, then
    * the remaining spans; Kotlin appends part by part). */
  def templateFold(first: String, parts: List[(String, ujson.Obj)]): ujson.Obj =
    parts.foldLeft(ujson.Obj("k" -> "str", "v" -> first)) { case (acc, (op, p)) =>
      ujson.Obj("k" -> "binop", "op" -> op, "a" -> acc, "b" -> p)
    }

  /** ECMA-262 §12.9.6 TV ("template value") of one template segment, from its RAW text
    * (jssrc2cpg's segment literal is the raw source between the delimiters, wrapped in
    * double quotes -- `\n` arrives as backslash + `n`). Line terminators: CR LF and CR
    * are LF (TV of LineTerminatorSequence); LS/PS are themselves. Escapes: the single
    * escape characters `' " \ b f n r t v`; `\0` not followed by a digit; `\xHH`;
    * `\uHHHH` and `\u{H...}`; a backslash before a line terminator (LineContinuation) is
    * nothing; any other character after a backslash is itself (NonEscapeCharacter --
    * this is how `` \` ``, `\$` and `\{` read). `None`, never a guess, for what is a
    * SyntaxError in an untagged template (`\1`..`\9`, `\0` before a digit, a malformed
    * hex/unicode escape) and for a surrogate code unit, which a Core string (Unicode
    * scalar values) cannot hold. */
  def jsTemplateCooked(raw: String): Option[String] = {
    val out = new StringBuilder
    var i = 0
    def isHex(ch: Char) = Character.digit(ch, 16) >= 0
    def scalar(cp: Int): Boolean =
      if (cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) false
      else { out.appendAll(Character.toChars(cp)); true }
    while (i < raw.length) {
      val c = raw.charAt(i)
      if (c == '\r') {
        out.append('\n'); i += 1
        if (i < raw.length && raw.charAt(i) == '\n') i += 1
      } else if (c != '\\') {
        if (Character.isSurrogate(c)) {
          // A well-formed pair in the source is one scalar value; a lone half is not.
          if (Character.isHighSurrogate(c) && i + 1 < raw.length && Character.isLowSurrogate(raw.charAt(i + 1))) {
            out.append(c).append(raw.charAt(i + 1)); i += 2
          } else return None
        } else { out.append(c); i += 1 }
      } else if (i + 1 >= raw.length) return None
      else {
        val e = raw.charAt(i + 1)
        i += 2
        e match {
          case '\'' => out.append('\'')
          case '"'  => out.append('"')
          case '\\' => out.append('\\')
          case 'b'  => out.append('\b')
          case 'f'  => out.append('\f')
          case 'n'  => out.append('\n')
          case 'r'  => out.append('\r')
          case 't'  => out.append('\t')
          case 'v'  => out.append('\u000b')
          case '0' if !(i < raw.length && raw.charAt(i).isDigit) => out.append('\u0000')
          case d if d.isDigit => return None
          case 'x' =>
            if (i + 2 <= raw.length && isHex(raw.charAt(i)) && isHex(raw.charAt(i + 1))) {
              out.append(Integer.parseInt(raw.substring(i, i + 2), 16).toChar); i += 2
            } else return None
          case 'u' =>
            if (i < raw.length && raw.charAt(i) == '{') {
              val close = raw.indexOf('}', i)
              val hex = if (close < 0) "" else raw.substring(i + 1, close)
              if (hex.isEmpty || hex.length > 8 || !hex.forall(isHex)) return None
              if (!scalar(Integer.parseInt(hex, 16))) return None
              i = close + 1
            } else if (i + 4 <= raw.length && raw.substring(i, i + 4).forall(isHex)) {
              if (!scalar(Integer.parseInt(raw.substring(i, i + 4), 16))) return None
              i += 4
            } else return None
          case '\r' => if (i < raw.length && raw.charAt(i) == '\n') i += 1
          case '\n' | '\u2028' | '\u2029' => ()   // LineContinuation: LF, LS, PS
          case other =>
            if (Character.isSurrogate(other)) return None
            out.append(other)
        }
      }
    }
    Some(out.toString)
  }

  /** A JavaScript/TypeScript template literal. jssrc2cpg emits `<operator>.formatString`
    * over the alternating parts `seg0, e1, seg1, ..., en, segn`: n+1 segment literals
    * (raw text, see `jsTemplateCooked`) around n substitutions. ECMA-262 §13.2.8.6: the
    * value is the concatenation of each segment's TV and each substitution's
    * `ToString(value)` (§7.1.17) -- the `js:tpl` arm, which reproduces ToString exactly
    * on strings, booleans and integral Numbers below 10^21 and is a NAMED run-time hole
    * on everything else (`op:formatString:js-float` etc.), since a float's shortest
    * round-trip spelling, `null` vs `undefined` (one `Val.unit` in Core) and an
    * object's `toString` are not modelled. Any other part shape is a static hole. */
  def jsTemplate(kids: List[AstNode]): ujson.Obj = {
    val ks = kids.sortBy(_.order)
    val segs = ks.zipWithIndex.collect { case (k, i) if i % 2 == 0 => k }
    val subs = ks.zipWithIndex.collect { case (k, i) if i % 2 == 1 => k }
    val segText: List[Option[String]] = segs.map {
      case l: Literal if l.code.length >= 2 && l.code.head == '"' && l.code.last == '"' =>
        jsTemplateCooked(l.code.substring(1, l.code.length - 1))
      case _ => None
    }
    val wellShaped = ks.size % 2 == 1 && segs.forall {
      case l: Literal => l.code.length >= 2 && l.code.head == '"' && l.code.last == '"'
      case _ => false
    }
    if (!wellShaped) hole("op:formatString:shape")
    else if (segText.exists(_.isEmpty)) hole("op:formatString:escape")
    else {
      val texts = segText.map(_.get)
      val parts = subs.zip(texts.tail).flatMap { case (e, t) =>
        ("js:tpl", expr(e)) ::
          (if (t.isEmpty) Nil else List(("js:tpl", ujson.Obj("k" -> "str", "v" -> t))))
      }
      templateFold(texts.head, parts)
    }
  }

  /** The body of a Kotlin string literal, split into literal text (escapes decoded) and
    * template-entry source text, from the literal's own `code` -- the Kotlin frontend
    * records only the substitutions as children (`<operator>.formattedValue`), never the
    * literal segments. Kotlin grammar (§ "String templates"): in an ordinary `"..."` the
    * escapes are `\t \b \n \r \' \" \\ \$` and `\uXXXX`; a `"""..."""` raw string has no
    * escapes at all. `$` followed by an identifier is a simple entry `$name`; `${` opens
    * an expression entry closed by its matching `}` (nested braces, string and char
    * literals inside it are skipped as units); any other `$` is a literal dollar.
    * `None` for anything else -- the caller then keeps a hole. */
  def ktTemplateSplit(code: String): Option[List[Either[String, String]]] = {
    val raw = code.length >= 6 && code.startsWith("\"\"\"") && code.endsWith("\"\"\"")
    if (!raw && !(code.length >= 2 && code.head == '"' && code.last == '"')) return None
    val body = if (raw) code.substring(3, code.length - 3) else code.substring(1, code.length - 1)
    // A raw string's CR is whatever the file's line endings were; not guessed at.
    if (body.contains('\r')) return None
    // End (exclusive) of a string literal starting at `j` (on its opening quote), or -1.
    def skipString(j: Int): Int = {
      val triple = body.startsWith("\"\"\"", j)
      var k = j + (if (triple) 3 else 1)
      while (k < body.length) {
        if (triple && body.startsWith("\"\"\"", k)) {
          var e = k + 3
          while (e < body.length && body.charAt(e) == '"') e += 1   // `""""` closes late
          return e
        }
        val ch = body.charAt(k)
        if (!triple && ch == '\\') k += 2
        else if (!triple && ch == '"') return k + 1
        else if (ch == '$' && k + 1 < body.length && body.charAt(k + 1) == '{') {
          val e = skipBraces(k + 2); if (e < 0) return -1; k = e
        } else k += 1
      }
      -1
    }
    // Index just past the `}` closing an expression entry whose text starts at `j`, or -1.
    def skipBraces(j: Int): Int = {
      var depth = 1
      var k = j
      while (k < body.length) {
        body.charAt(k) match {
          case '{' => depth += 1; k += 1
          case '}' => depth -= 1; k += 1; if (depth == 0) return k
          case '"' => val e = skipString(k); if (e < 0) return -1; k = e
          case '\'' =>
            val close = body.indexOf('\'', k + (if (k + 1 < body.length && body.charAt(k + 1) == '\\') 3 else 2))
            if (close < 0) return -1; k = close + 1
          case _ => k += 1
        }
      }
      -1
    }
    val parts = scala.collection.mutable.ListBuffer.empty[Either[String, String]]
    val lit = new StringBuilder
    def flush(): Unit = { parts += Left(lit.toString); lit.clear() }
    var i = 0
    while (i < body.length) {
      val c = body.charAt(i)
      if (c == '$' && i + 1 < body.length && body.charAt(i + 1) == '{') {
        val end = skipBraces(i + 2)
        if (end < 0) return None
        flush(); parts += Right(body.substring(i + 2, end - 1).trim); i = end
      } else if (c == '$' && i + 1 < body.length && body.charAt(i + 1) == '`') return None
      else if (c == '$' && i + 1 < body.length &&
               (Character.isLetter(body.charAt(i + 1)) || body.charAt(i + 1) == '_')) {
        var k = i + 1
        while (k < body.length && (Character.isLetterOrDigit(body.charAt(k)) || body.charAt(k) == '_')) k += 1
        flush(); parts += Right(body.substring(i + 1, k)); i = k
      } else if (!raw && c == '\\') {
        if (i + 1 >= body.length) return None
        body.charAt(i + 1) match {
          case 't'  => lit.append('\t'); i += 2
          case 'b'  => lit.append('\b'); i += 2
          case 'n'  => lit.append('\n'); i += 2
          case 'r'  => lit.append('\r'); i += 2
          case '\'' => lit.append('\''); i += 2
          case '"'  => lit.append('"'); i += 2
          case '\\' => lit.append('\\'); i += 2
          case '$'  => lit.append('$'); i += 2
          case 'u' if i + 6 <= body.length &&
                      body.substring(i + 2, i + 6).forall(ch => Character.digit(ch, 16) >= 0) =>
            val u = Integer.parseInt(body.substring(i + 2, i + 6), 16)
            if (u >= 0xD800 && u <= 0xDFFF) return None
            lit.append(u.toChar); i += 6
          case _ => return None
        }
      } else if (Character.isSurrogate(c)) {
        if (Character.isHighSurrogate(c) && i + 1 < body.length && Character.isLowSurrogate(body.charAt(i + 1))) {
          lit.append(c).append(body.charAt(i + 1)); i += 2
        } else return None
      } else { lit.append(c); i += 1 }
    }
    flush()
    Some(parts.toList)
  }

  /** Static types whose Kotlin `toString()` is the decimal spelling of the integer Core
    * holds (`kotlin.Int`/`Long`/`Short`/`Byte`, as the frontend names them). `Char` is
    * NOT here: Core holds a Kotlin char as its code point (`charLiteralIsNumeric`), and
    * `"$c"` prints the character, not the number. */
  lazy val ktIntegralTypes = Set("int", "long", "short", "byte", "java.lang.Integer", "java.lang.Long",
    "java.lang.Short", "java.lang.Byte", "kotlin.Int", "kotlin.Long", "kotlin.Short", "kotlin.Byte")
  lazy val ktCharTypes = Set("char", "java.lang.Character", "kotlin.Char")

  /** A Kotlin string template (`"a $x ${f(y)}"`). The literal segments come from the
    * literal's source text (`ktTemplateSplit`); every template entry found there must
    * be, in order, exactly the source text of the matching `formattedValue` child, or
    * the split is not trusted and the whole template stays a hole. Each entry is
    * `String.valueOf(value)` (Kotlin compiles a template to `StringBuilder.append` of
    * each part): the `kt:tpl` arm appends strings and booleans as Kotlin spells them,
    * `kt:tpl:integral` (a part statically typed as an integer) also integers; a float
    * (`Double.toString` is not modelled), `null`, an object (its `toString()`) and an
    * integer of unknown static type (it may be a `Char`'s code point) are named
    * run-time holes. A char-typed entry is a static hole unless it is a plain character
    * literal (`${'$'}`, the raw-string idiom), which is that character. */
  def ktTemplate(c: Call, kids: List[AstNode]): ujson.Obj = {
    val fvs = kids.sortBy(_.order)
    val split = ktTemplateSplit(c.code.trim)
    val entries = split.map(_.collect { case Right(t) => t }).getOrElse(Nil)
    val fvOk = fvs.forall {
      case f: Call => callName(f) == "<operator>.formattedValue" && kidsOf(f).size == 1
      case _ => false
    }
    // Not a `"..."`/`"""..."""` literal this reads (e.g. a multi-dollar `$$"..."`), or an
    // escape it does not decode.
    if (split.isEmpty) hole("op:formatString:kt-literal")
    else if (!fvOk || entries.size != fvs.size ||
             entries.zip(fvs).exists { case (t, f) => t != f.code.trim })
      hole("op:formatString:shape")
    else {
      val items = split.get
      val first = items.headOption match { case Some(Left(t)) => t; case _ => "" }
      val rest = items match { case Left(_) :: tl => tl; case all => all }
      var fvIt = fvs
      val parts: List[Either[String, (String, ujson.Obj)]] = rest.flatMap {
        case Left(t) => if (t.isEmpty) Nil else List(Right(("kt:tpl", ujson.Obj("k" -> "str", "v" -> t))))
        case Right(_) =>
          val f = fvIt.head; fvIt = fvIt.tail
          val v = kidsOf(f).head
          val ty = bareType(staticTypeOf(v))
          v match {
            case l: Literal if ktCharTypes.contains(ty) || l.code.trim.startsWith("'") =>
              val t = l.code.trim
              if (t.length == 3 && t.head == '\'' && t.last == '\'' && t(1) != '\\' && !Character.isSurrogate(t(1)))
                List(Right(("kt:tpl", ujson.Obj("k" -> "str", "v" -> t(1).toString))))
              else List(Left("kt-char"))
            case _ if ktCharTypes.contains(ty) || ktCharTypes.contains(bareType(nodeType(f))) =>
              List(Left("kt-char"))
            case _ =>
              val op = if (ktIntegralTypes.contains(ty)) "kt:tpl:integral" else "kt:tpl"
              List(Right((op, expr(v))))
          }
      }
      parts.collectFirst { case Left(r) => r } match {
        case Some(r) => hole("op:formatString:" + r)
        case None    => templateFold(first, parts.collect { case Right(p) => p })
      }
    }
  }

  /** C++'s receiver is spelled `this`; Core's — the name `applyFunc` binds a method's
    * receiver to — is `self`. Without this rename `this->f` translated to a read of an
    * unbound name, which is the vacuous outcome: an `Expr.field` on `unit`, holing at run
    * time for a reason that had nothing to do with pointers. The rename is what makes the
    * `indirectFieldAccess` mapping actually reach a heap object. */
  /** The text of a Python string literal, allowing an `r`/`u` prefix and triple quotes.
    * `None` when the code is not a string literal at all. Deliberately does NOT accept a
    * `b` prefix: bytes are a type Core does not have and must stay a hole. */
  def pyStringLit(c: String): Option[String] = {
    val re = "(?is)^([ruRU]{0,2})(\"\"\"|'''|\"|')(.*)\\2$".r
    c match {
      // A raw literal (`r'...'`) keeps its backslashes (Lexical analysis § "String and
      // Bytes literals": "the backslash is left in the result"); every other literal has
      // its escapes decoded as the lexer decodes them, so `'a\nb'` is two lines and not
      // a backslash and an `n` -- the silent wrong value the old identity mapping gave.
      case re(prefix, _, body) =>
        if (prefix.toLowerCase.contains("r")) Some(body) else pyDecodeEscapes(body)
      case _ => None
    }
  }
  // JLS §15.8.3: `this` "denotes a value that is a reference to the object for which the
  // instance method was invoked". Core binds that object under `self` (`selfEnv`), so
  // the identifier is renamed for Java exactly as it is for C++ -- without this every
  // `this.x` in a Java method read `unit` from an unbound name (559 sites in the gson
  // corpus).
  def localName(n: String): String = if ((cppFile || jsLikeFile || javaFile) && n == "this") "self" else n

  /** Source scope wins over Joern's inferred target for a Python local callable.
    * Read a nonlocal box through the same path as an ordinary identifier value. */
  def pythonValueCallee(c: Call): Option[ujson.Obj] =
    // `factory()()` shares its source anchor with the inner `factory()` call.
    // Only the named call may use that inner call's lexical-name metadata.
    if (!pyFile) None else pythonSourceInfo(c, "value_calls").filter(_.str == c.name).map { value =>
      val name = localName(value.str)
      if (isBoxed(name)) boxField(name) else ujson.Obj("k" -> "name", "v" -> name)
    }.orElse {
      pythonSourceInfo(c, "global_value_calls").filter(v => v.str == c.name ||
        v.str == mangleName(c.name, currentClass)).map(value => pythonModuleRead(value.str))
    }

  def pythonModuleRead(name: String): ujson.Obj =
    ujson.Obj("k" -> "field", "a" -> moduleRef(currentModuleFull), "f" -> name)

  def pythonGlobalBinding(i: Identifier): Option[String] =
    // Frontend temporaries can reuse a source name's location. Its spelling must
    // agree too: the temporary for Cell(x) is not a new read of the class Cell.
    if (!pyFile) None else pythonSourceInfo(i, "global_names").map(_.str).filter(name =>
      name == i.name || name == mangleName(i.name, currentClass))

  /** `except E as N:` binds N (Python §8.4.1) -- an identifier that is one of the handler bindings.
    * Lives beside `localName`: a script `def` may not forward-reference a later `def` across a `val`. */
  def isExcBinding(n: AstNode): Boolean = n match {
    case i: Identifier => exceptionBindings.contains(localName(i.name))
    case _             => false
  }


  /** Every represented name -- builtin or corpus -- that is one of `types` or derives from
    * one: the `except` clause's accepted set, closed over both hierarchies. */
  def acceptedFor(types: List[String], info: ujson.Value): List[String] = {
    val bb = excBasesOf(info)
    val builtin = representedOf(info).filter(n => types.contains(n) || bb.getOrElse(n, Nil).exists(types.contains))
    val corpus  = corpusExceptionClasses(bb).filter(c => types.contains(c) || excAncestors(c, bb).exists(types.contains))
    (builtin ++ corpus).distinct.sorted
  }
  /** Names bound by an enclosing `except E as name:` while its handler is translated. A
    * read of `name.attr` or `str(name)` inside is a payload read Core cannot answer. */
  // ---- expressions ----------------------------------------------------------
  /** A bound as an expression: `unit` for an omitted/`None` bound, else the expression.
    * `unit` is what `Expr.slice` means by "use the default" -- see `Syntax.lean`. Defined
    * beside `expr` for the same reason `sliceBoundV` sits beside `exprV`: a script
    * forward reference may not cross a `val`. */
  def sliceBoundJson(b: AstNode): ujson.Obj =
    if (isNoneBound(b)) ujson.Obj("k" -> "unit") else expr(b)

  /** A Java cast (JLS §5.5). To an integral primitive it is a narrowing or widening
    * primitive conversion, §5.1.2/§5.1.3: Core's `cast:<width>` unary operator, whose
    * `.int` arm is §5.1.3's "discards all but the n lowest order bits" and whose `.float`
    * arm under `.java` is the round-toward-zero-then-saturate rule (`Semantics.lean`,
    * `javaFloatToIntegral`). `char` is a 16-bit unsigned type (§4.2.1), hence `u16`. A
    * cast to `float`/`double` is a rounding conversion Core does not model for Java
    * yet, and a reference cast may throw `ClassCastException` at run time (§5.5.1) --
    * both keep their own hole names so the ledger tells them apart. */
  def javaCast(kids: List[AstNode]): ujson.Obj = {
    val target = staticTypeOf(kids(0)).trim
    val width = target match {
      case "byte"  => Some("i8")
      case "short" => Some("i16")
      case "char"  => Some("u16")
      case "int"   => Some("i32")
      case "long"  => Some("i64")
      case _       => None
    }
    width match {
      case Some(w) => ujson.Obj("k" -> "unop", "op" -> ("cast:" + w), "a" -> expr(kids(1)))
      case None =>
        if (target == "float" || target == "double") hole("op:cast:java-floating")
        else hole("op:cast:java-reference")
    }
  }

  def expr(n: AstNode): ujson.Obj = unwrapMacro(n) match {
    // A Kotlin `?.` receiver already evaluated into a temporary (`ktSafeCallV`).
    case x if ktReceiverTemp.nonEmpty && ktReceiverTemp.contains(x.id()) => ktReceiverTemp(x.id())
    case c: Call if ktFile && ktSafeCallReceiver(c) != Right(None) => ktSafeCallPure(c)
    case c: Call if hoistedIncrements.contains(c.id) => hoistedIncrements(c.id)
    case l: Literal =>
      val c0 = l.code.trim
      // String-literal prefixes: L"x" (wide), u8"x", u"x", U"x". The prefix selects an
      // encoding Core does not model; the *content* is what the program uses, and
      // dropping the prefix is exactly what `unquoted` already does for the quotes.
      //
      // Python's `u'x'` is the same object as `'x'` — the prefix has been a no-op since
      // 3.0 and exists only for 2/3 compatibility — but only the double-quoted spelling
      // was stripped, so every `u'...'` in the corpus was reported as an unparsed
      // literal. `b'x'` is *not* covered: bytes are a distinct type Core does not have,
      // and calling one a `str` would be a wrong value rather than a missing one.
      // The single-quoted forms are **Python only**, deliberately: `L'a'` and `u'a'` in
      // C++ are wide/char16_t *character* constants, which are integers, and stripping
      // the prefix there would turn a number into a string.
      val c =
        if (c0.length >= 3 && (c0.startsWith("L\"") || c0.startsWith("u\"") || c0.startsWith("U\""))) c0.drop(1)
        else if (c0.length >= 4 && c0.startsWith("u8\"")) c0.drop(2)
        else if (pyFile && c0.length >= 3 && (c0.startsWith("u'") || c0.startsWith("U'"))) c0.drop(1)
        else c0
      val unquoted =
        if (c.length >= 2 && (c.head == '"' || c.head == '\'')) c.drop(1).dropRight(1) else c
      parseIntLiteral(c) match {
        case Some(i) => intLit(i)
        case None =>
          if (c == "True" || c == "true")        ujson.Obj("k" -> "bool", "v" -> true)
          else if (c == "False" || c == "false") ujson.Obj("k" -> "bool", "v" -> false)
          // `nullptr` is not a number and not a string: it is the absence of an object,
          // and `Val.unit` is the one value Core has that no `Val.ref` is equal to. That
          // makes `p == nullptr` answer `false` for every allocated object, which is the
          // right answer, and `Val.unit` for a *dereferenced* null is not reachable
          // because dereference is itself a hole.
          // `007-reduce-remaining-holes-2` US1: `NULL` (the standard C/C++ macro spelling,
          // all-caps) was missing here -- it fell through to the bare-identifier check below
          // and was mislabeled `import:operand` (a label meant for Python's `import` operand
          // shape) on every C/C++ file, live-CPG-sampled at 1,927 of 1,927 non-Python
          // `import:operand` hits on the SQLite corpus (research.md US1 sampling results).
          else if (c == "None" || c == "null" || c == "nil" || c == "nullptr" || c == "NULL")
            ujson.Obj("k" -> "unit")
          // A float is not a string. Core has no floats, so this is a hole, not a lie.
          // Float forms, including the C/C++ `f`/`F`/`l`/`L` suffix and exponent-only
          // spellings (`1e300`). These were falling through to `lit:unquoted`, which
          // reported a *parsing* failure for something we simply do not model yet —
          // wrong label, wrong remedy. `Autoform/Lang/Core/Float.lean` models IEEE-754,
          // so emitting `Lit.float` here is real pending work, not a permanent hole.
          else if (c.matches("""[-+]?(\d+\.\d*|\.\d+|\d+)([eE][-+]?\d+)?[fFlL]?""") &&
                   c.exists(ch => ch == '.' || ch == 'e' || ch == 'E'))
            // `Autoform/Lang/Core/Float.lean` models IEEE-754 by bit pattern and has sat in
            // the tree, fully verified and entirely unused by the pipeline, since it was
            // written. The decimal text is emitted here and `render_lean.py` converts it to
            // the exact binary64 pattern: Python's float() is correctly rounded, and it is
            // the same conversion `Float.lean` names in its own docstring.
            ujson.Obj("k" -> "float", "v" -> c)
          // Joern synthesises `<global>` as a namespace marker. It is not a literal the
          // source contains, and counting it as an unparsed one overstated the literal
          // problem roughly tenfold on V8.
          else if (c == "<global>") hole("lit:joern-synthetic")
          // A PREFIXED or TRIPLE-QUOTED Python string. r"\d+" is an ordinary `str`: the
          // prefix only suppresses escape processing at parse time, and `unquoted` does no
          // escape processing anyway -- so a raw string is precisely the case the existing
          // path was already correct for, and it was refused only because it does not
          // start with a quote. 404 `lit:unquoted` holes on Ansible were these, mostly
          // regexes.
          //
          // Triple quotes are fixed here too: `unquoted` dropped ONE character from each
          // end, so a triple-quoted string kept two stray quotes at each end. That is a
          // wrong VALUE rather than a hole -- the silent kind.
          //
          // `b`/`rb`/`br` cannot match (the prefix class is `[ruRU]`), so bytes still
          // reach `lit:bytes`; `f"..."` cannot match either, because after an empty
          // prefix the next character must be a quote.
          else if (pyFile && pyStringLit(c).isDefined)
            ujson.Obj("k" -> "str", "v" -> pyStringLit(c).get)
          // `010-reach-90pct-hole-free`: `'x'` in C/C++/Java/Kotlin/Go is a NUMBER (the
          // character/rune's own codepoint), not a one-letter string -- checked before
          // the generic quoted-literal case just below, which would otherwise silently
          // mistranslate it as `Val.str "x"`. See `charLiteralIsNumeric`'s own doc
          // comment for the live-confirmed silent-wrong-answer bug this closes
          // (`*p == 'x'` compiling with zero holes and always evaluating false, since
          // `strByte` returns the byte's own integer value). A recognised escape or
          // plain single character resolves to its codepoint; anything else (a
          // multi-character literal, an escape this does not recognise) falls through
          // to the ordinary string case below, unchanged from before this fix -- never
          // a guess.
          else if (charLiteralIsNumeric && c.length >= 3 && c.head == '\'' && c.last == '\'' &&
                   charLiteralValue(unquoted).isDefined)
            intLit(charLiteralValue(unquoted).get)
          // A Go RAW string literal. Go spec, "String literals": "Raw string literals are
          // character sequences between back quotes, as in `foo`. [...] the value of a raw
          // string literal is the string composed of the uninterpreted (implicitly UTF-8-
          // encoded) characters between the quotes; in particular, backslashes have no
          // special meaning and the string may contain newlines. Carriage return characters
          // ('\r') inside raw string literals are discarded from the raw string value."
          // So: strip the back quotes, drop `\r`, process nothing else. `DefaultTableFormat`
          // in the Go corpus is this shape; it was `lit:unquoted` because it does not start
          // with a quote character.
          else if (goFile && c.length >= 2 && c.head == '`' && c.last == '`')
            ujson.Obj("k" -> "str", "v" -> c.drop(1).dropRight(1).replace("\r", ""))
          else if (c.headOption.exists(ch => ch == '"' || ch == '\''))
            ujson.Obj("k" -> "str", "v" -> unquoted)
          else if (c.isEmpty) ujson.Obj("k" -> "unit")
          // A bare dotted identifier in literal position is not a literal at all: the
          // Python frontend synthesises these as the *operands of import statements*
          // (`__future__`, `annotations`, `ansible.errors`, `typing`, `os`). Filing them
          // under `lit:unquoted` reported a literal-parsing problem and pointed at the
          // wrong remedy -- on Ansible it hid 2,157 import operands inside a label that
          // says "we could not read this number". Naming them `import:operand` puts them
          // with the other import holes, where the actual work is.
          // `007-reduce-remaining-holes-2` US1: guarded by `pyFile`, matching every sibling
          // branch in this chain -- this label means Python's import-operand shape
          // specifically, and was previously reachable on any file. Live-CPG sampling on the
          // SQLite (C) corpus found 100% of what this let through was `NULL` (now handled
          // above); this guard is the correctness fix for any other, unsampled case, so a
          // non-Python bare identifier falls through to the ordinary `lit:unquoted` catch-all
          // below instead of being mislabeled as a Python import operand.
          else if (pyFile &&
                   (c.matches("""[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*""") ||
                    c == "."))
            hole("import:operand")
          // `b'...'` / `rb"..."`: a **bytes** literal. Python Language Reference §2.5.5
          // (Bytes literals): they "produce an instance of the bytes type instead of the
          // str type" and "may only contain ASCII characters". Core has `str` and no
          // `bytes`, and the two are not interchangeable in Python 3 (`b'a' == 'a'` is
          // `False`), so encoding one as a `Val.str` would be a wrong TYPE -- the silent
          // kind of error; this is a missing value type, not a parsing failure, and the
          // label says which. A `Val.bytes` touches every exhaustive match over `Val`
          // (FuelMono, ExcSafe, Ledger, Basis); it stays a hole until that is done.
          else if (pyFile && c.matches("""(?i)(b|rb|br)['"].*"""))
            hole("lit:bytes")
          // `...` — the `Ellipsis` singleton, which Python uses as a stub body and as a
          // typing placeholder. A value Core does not have, again not a parse failure.
          else if (pyFile && c == "...") hole("lit:ellipsis")
          // Unquoted, non-numeric, non-identifier literal code. Calling it a string would
          // be inventing a value.
          else hole("lit:unquoted")
      }
    // `003-box-address-taken-locals`: a plain read of a boxed local/parameter reads
    // the box's one field instead of the name directly -- `x` itself now holds the
    // `Val.ref`, not the value (see `boxedLocals`, `boxableName`).
    case i: Identifier if isBoxed(localName(i.name)) => boxField(localName(i.name))
    // `006-reduce-remaining-holes`, Story 5: array-to-pointer decay -- a boxed
    // array read as a bare VALUE (an assignment RHS, a binop operand, ...) is,
    // in C, the address of its first element; `&a[i]`/`a[i]` themselves are
    // intercepted earlier (`callExpr`'s `addressOf`/`indexOps` cases), never
    // reaching this generic identifier-read case, so this rule cannot fire on
    // those and mistranslate an ordinary index into a decayed pointer.
    case i: Identifier if boxedArrays.contains(localName(i.name)) =>
      ujson.Obj("k" -> "irefIndex", "a" -> ujson.Obj("k" -> "name", "v" -> localName(i.name)),
                "i" -> intLit(0))
    case i: Identifier if pyFile && pythonSourceInfo(i, "class_refs").isDefined =>
      // A builtin exception CLASS is not the string representing an INSTANCE.
      // The reserved function-value name also preserves `kind = ValueError; raise kind`.
      ujson.Obj("k" -> "fnref", "v" -> ("$pythonExceptionClass$" + pythonSourceInfo(i, "class_refs").get.str))
    case i: Identifier if pythonGlobalBinding(i).isDefined =>
      pythonModuleRead(pythonGlobalBinding(i).get)
    case i: Identifier if cGlobalRef(i) && !cGlobalUsable(i.name) => hole("global:no-value:" + i.name)
    case i: Identifier if cGlobalRef(i) => ujson.Obj("k" -> "name", "v" -> i.name)
    case i: Identifier if cppFile && cxxConstRead(i).isDefined => cxxConstRead(i).get
    case i: Identifier if cppFile && cUndefinedName(i) =>
      factRequests += (("constant", Option(currentFile).getOrElse(""), i.lineNumber.map(_.intValue).getOrElse(0), i.name))
      hole("name:no-value:" + i.name)
    case i: Identifier        => ujson.Obj("k" -> "name", "v" -> localName(i.name))
    case p: MethodParameterIn if boxedLocals.contains(p.name) => boxField(p.name)
    case p: MethodParameterIn => ujson.Obj("k" -> "name", "v" -> p.name)
    // A function/method or a class used as a value. Whether it needs to carry the
    // enclosing environment is decided by `capturesEnv`, above.
    case m: MethodRef         => pythonDefinitionGap(m).map(hole).getOrElse(fnValue(m.methodFullName))
    case t: TypeRef           => typeValue(t.typeFullName)
    case c: Call              => callExpr(c)
    case b: Block             => blockExpr(b)
    // A control structure reached in *expression* position. This is only ever the tail of
    // a BLOCK that `blockExpr` was asked for the value of, and on V8 it is macro fallout:
    // `CHECK_EQ(a, b)` expands to `do { ... } while (false)`, and the frontend hands the
    // expansion back where an argument was expected. A statement has no value, so there is
    // nothing to translate — but *which* statement it was decides whether the remedy is a
    // frontend fix (`DO`, a macro body) or a real language feature Core lacks, so the
    // label carries it instead of merging them all under one count.
    case cs: ControlStructure => controlStructureExpr(cs)
    case other                => hole("expr:" + other.label)
  }

  /** A control structure in EXPRESSION position, which on V8 is always macro fallout.
    *
    * 326 of these in `base.cpg`, and they were one undifferentiated label. They are four
    * different things with four different remedies, and eliding them uniformly would be
    * silently wrong for all but one:
    *
    *   - `USE(x)` is defined as `(void)x`. It is EXACTLY a no-op, the same argument as an
    *     elided uncontended lock, so it becomes `unit` and is counted.
    *   - `UNREACHABLE()` and `IMMEDIATE_CRASH()` ABORT. Translating them to `unit` would
    *     let control continue past a point the program guarantees it does not reach --
    *     the one direction that turns a missing feature into a wrong answer. They keep a
    *     hole, now named, so the count is attributable to "Core has no abort".
    *   - `CHECK*` is an assertion. Eliding it ASSUMES it passes, which is a real
    *     assumption rather than an exactness argument, so it stays a hole and says so.
    *   - `GET_HIGH_WORD`/`EXTRACT_WORDS` write through out-parameters: they COMPUTE. An
    *     elision would drop the computation, which is the silent-wrong class.
    */
  def controlStructureExpr(cs: ControlStructure): ujson.Obj = {
    val code  = cs.code.trim
    val macro_ = "^([A-Z_][A-Z0-9_]*)\\s*\\(".r.findFirstMatchIn(code).map(_.group(1))
    macro_ match {
      case Some("USE") =>
        useElided += 1
        ujson.Obj("k" -> "unit")
      case Some(n) if n == "UNREACHABLE" || n == "IMMEDIATE_CRASH" =>
        hole("expr:abort:" + n)
      case Some(n) if n.startsWith("CHECK") || n.startsWith("DCHECK") =>
        hole("expr:assert:" + n)
      case Some(n) =>
        hole("expr:macro:" + n)
      case None =>
        hole("expr:CONTROL_STRUCTURE:" + cs.controlStructureType)
    }
  }

  def exprs(ns: List[AstNode]): ujson.Arr = ujson.Arr.from(ns.map(expr))

  // ---- the calling convention ------------------------------------------------
  //
  // Three argument shapes that a flat positional list cannot express, and that this
  // exporter previously either holed or -- worse -- dropped in silence:
  //
  //   f(*xs)     `<operator>.starredUnpack` wrapping the operand. Was `op:starredUnpack`,
  //              36 holes on `cachetools`, the largest single category.
  //   f(**d)     an argument carrying ARGUMENT_NAME `<keyword_dict>` and ARGUMENT_INDEX
  //              -1. Because the old code selected arguments by `argumentIndex >= 1`,
  //              this was **silently discarded**: `hashkey(*args, **kwargs)` translated
  //              to a call that passed no keywords at all, and nothing counted it.
  //   f(k = v)   an argument carrying its parameter's name. Discarded the same way --
  //              `_wrapper(..., info = make_info)` lost `info`.
  //
  // The last two are the §31 category exactly: well-typed output that type-checked,
  // counted as translated, and did the wrong thing. They are now expressed.

  /** The ARGUMENT_NAME a keyword argument carries, if it is one. */
  def argName(n: AstNode): Option[String] = n match {
    case e: Expression => e.argumentName
    case _             => None
  }

  def isKeywordArg(n: AstNode): Boolean = argName(n).isDefined

  /** Python type recovery adds METHOD_REF/TYPE_REF metadata beside an existing
    * argument (negative source order, a fresh positive argument index, same code).
    * It is not another evaluated operand. Keep the original source expression so
    * runtime method binding and receiver effects are preserved. */
  def callOperands(c: Call): List[AstNode] = {
    val kids = kidsOf(c)
    if (!pyFile || callName(c).startsWith("<operator>")) kids
    else kids.filterNot { n =>
      val reference = n.isInstanceOf[MethodRef] || n.isInstanceOf[TypeRef]
      reference && n.order < 0 && kids.exists { source =>
        source.id != n.id && source.order >= 0 && source.code == n.code &&
          (aidx(source) >= 1 || isKeywordArg(source))
      }
    }
  }

  /** One positional argument, recognising `*e`. Outside an argument list a starred
    * unpack has no Core form and stays the hole it was. */
  def argExpr(n: AstNode): ujson.Value = n match {
    case c: Call if callName(c) == "<operator>.starredUnpack" =>
      kidsOf(c) match {
        case one :: Nil => ujson.Obj("k" -> "starred", "a" -> expr(one))
        // A starred unpack is unary in every frontend we have seen; a different arity is
        // a shape we have not seen and must not guess at.
        case _          => hole("op:starredUnpack-arity")
      }
    // `009-reduce-remaining-holes-4`: `z` passed WHOLE to another function, `z` a
    // tracked byte cursor (`strCursorParams`) -- the value the callee should
    // receive is the REMAINING string from `z`'s own current position, not the
    // original whole string `expr(other)` would give it. See
    // `strCursorEligible`'s own doc comment for why THIS function specifically is
    // the one and only rendering site that needs to agree with its accounting.
    case i: Identifier if strCursorParams.contains(localName(i.name)) =>
      val nm = localName(i.name)
      ujson.Obj("k" -> "strFrom", "a" -> ujson.Obj("k" -> "name", "v" -> nm),
                "b" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")))
    case other => expr(other)
  }

  /** A call's arguments: positional (recognising `*e`) followed by keyword (`k = e` and
    * `**e`), in CPG order. */
  def argExprs(pos: List[AstNode], kw: List[AstNode]): ujson.Arr =
    ujson.Arr.from(pos.map(argExpr) ++ kw.map { a =>
      argName(a) match {
        case Some("<keyword_dict>") => ujson.Obj("k" -> "dstarred", "a" -> expr(a))
        case Some(k)                => ujson.Obj("k" -> "kwargE", "n" -> k, "a" -> expr(a))
        case None                   => expr(a)
      }
    })

  /** Substitute `name` occurrences in an already-translated tree. Used only for the
    * frontend's own `tmpN` temporaries, whose definitions we proved re-evaluable. */
  def substNames(v: ujson.Value, m: Map[String, ujson.Value]): ujson.Value = v match {
    case o: ujson.Obj =>
      val nm = for { k <- o.value.get("k") if k.str == "name"
                     x <- o.value.get("v"); r <- m.get(x.str) } yield r
      nm.getOrElse(ujson.Obj.from(o.value.map { case (k, x) => k -> substNames(x, m) }.toSeq))
    case a: ujson.Arr => ujson.Arr.from(a.value.map(substNames(_, m)))
    case other        => other
  }

  /** The class a C++ constructor call names, if it names one.
    *
    * Joern spells a constructor's `methodFullName` as `<qualified class>.<name>:<sig>`,
    * so `v8.internal.NumberParseIntHelper.NumberParseIntHelper:void(ANY,int)` is a
    * constructor exactly when the last two dotted segments agree. `ANY.ANY:void()` agrees
    * too and names nothing, and `int64_t.int64_t:void(int)` — the frontend's spelling of
    * `int64_t{1}` — names a *number*, not a class; both are rejected, because an
    * `Expr.alloc` of either would be a heap object standing in for something that is not
    * one. */
  def ctorClassOf(c: Call): Option[String] = {
    val segs = callName(c).takeWhile(_ != ':').split('.').filter(_.nonEmpty).toList
    segs.reverse match {
      case n :: p :: _ if n == p && n != "ANY" && !intTypeNames.contains(bareType(n)) &&
                          !nonClassScalars.contains(n) => Some(n)
      case _ => None
    }
  }

  /** C++ stack object construction: `Foo x(a, b);`.
    *
    * The frontend lowers it to three siblings —
    *
    *     <tmp>0 = <operator>.alloc
    *     Foo.Foo(a, b)
    *     <tmp>0
    *
    * — which is `Expr.alloc "Foo" [a, b]` and nothing else. Reading it as three
    * independent statements produced an `op:alloc` hole for a construct Core has had a
    * constructor for since the beginning; this is the second-largest purely-exporter gap
    * in the C++ ledger after `p->f`.
    *
    * The constructor *body* is reached because `emit` exports a C++ constructor under the
    * name `__init__`, which is the name `evalExpr`'s `.alloc` case looks for. Without that
    * the object would be allocated with no fields and every later `p->f` would read
    * `unit` — allocated, well-typed, and silently empty. */
  def ctorAlloc(ks: List[AstNode]): Option[ujson.Obj] = ks match {
    // JavaScript `new C(args)` -- ECMA-262 §13.3.5 EvaluateNew: the constructor is the
    // class named by the receiver of `<operator>.new`. A corpus class allocates and
    // runs its `<init>` (`Dialect.ctorName`); `new Map()` is an empty boxed dict, which
    // is what a Map IS to Core (keys → values, identity); any other constructor -- a
    // builtin Core has no model for, `new Promise(executor)`, a computed expression --
    // is a hole that names it, so the count says what is missing.
    case (asg: Call) :: (ctor: Call) :: (last: Identifier) :: Nil
        if jsLikeFile && callName(asg) == "<operator>.assignment" &&
           callName(ctor) == "<operator>.new" =>
      for {
        (tgt, rhs) <- kidsOf(asg) match {
                        case (i: Identifier) :: r :: Nil => Some((i, r))
                        case _                           => None
                      }
        if tgt.name == last.name
        if isOp(rhs, "<operator>.alloc") && kidsOf(rhs).isEmpty
      } yield kidsOf(ctor).find(aidx(_) == 0) match {
        case Some(i: Identifier) if classNames.contains(i.name) =>
          ujson.Obj("k" -> "alloc", "cls" -> i.name,
                    "args" -> exprs(kidsOf(ctor).filter(aidx(_) >= 1)))
        case Some(i: Identifier) if i.name == "Map" && kidsOf(ctor).count(aidx(_) >= 1) == 0 =>
          ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr())
        case Some(i: Identifier) => hole("op:new:" + i.name)
        case _                   => hole("op:new:computed-constructor")
      }
    case (asg: Call) :: (ctor: Call) :: (last: Identifier) :: Nil
        if callName(asg) == "<operator>.assignment" =>
      for {
        (tgt, rhs) <- kidsOf(asg) match {
                        case (i: Identifier) :: r :: Nil => Some((i, r))
                        case _                           => None
                      }
        if tgt.name == last.name
        if isOp(rhs, "<operator>.alloc") && kidsOf(rhs).isEmpty
        cls <- ctorClassOf(ctor)
      } yield ujson.Obj("k" -> "alloc", "cls" -> cls,
                        "args" -> exprs(kidsOf(ctor).filter(aidx(_) >= 1)))
    case _ => None
  }

  /** Is this childless `<operator>.alloc` sitting in the block shape `ctorAlloc` looks for
    * — so that the only thing that stopped the fold was `ctorClassOf` finding no class
    * name? Used purely to give the residual hole an accurate label. */
  def inCtorShape(alloc: Call): Boolean = {
    val asg = alloc.astParent
    val ok = asg match { case c: Call => callName(c) == "<operator>.assignment"
                         case _       => false }
    ok && (asg.astParent match {
      case b: Block => kidsOf(b).filterNot(_.isInstanceOf[Local]) match {
        case (_: Call) :: (ctor: Call) :: (_: Identifier) :: Nil => ctorClassOf(ctor).isEmpty
        case _ => false
      }
      case _ => false
    })
  }

  /** A BLOCK in *expression* position.
    *
    * pysrc2cpg lowers several expressions into a statement sequence ending in its value —
    * `d.pop(k)` becomes `tmp0 = d; tmp0.pop(k)`, `{}` becomes `tmp0 = {}; tmp0`. In
    * statement position `valueOf` splits that into a prelude plus a value, but an argument
    * has nowhere to put statements, so these were `expr:BLOCK` holes.
    *
    * They can be recovered exactly when the prelude is *inlinable*: every preceding
    * statement binds one of the frontend's own `tmpN` names to a re-evaluable expression.
    * Then substituting the definitions into the value is a pure renaming — no statement is
    * dropped (a pure binding has no effect) and no evaluation is reordered (the substituted
    * expression is evaluated exactly where the temporary was read, and evaluating it
    * earlier or later is unobservable). Hoisting an *impure* prelude out to the enclosing
    * statement would reorder it past the arguments evaluated before it, so anything that
    * does not fit the inlinable shape — generator expressions, most notably — stays a hole
    * with a label naming what defeated it. */
  /** A JavaScript array or object LITERAL, which jssrc2cpg lowers into a block on a fresh
    * `_tmp_N`:
    *
    *     [a, b]       =>  { _tmp_0 = __ecma.Array.factory(); _tmp_0.push(a); _tmp_0.push(b); _tmp_0 }
    *     {k: a, j: b} =>  { _tmp_1.k = a; _tmp_1.j = b; _tmp_1 }          (no allocation at all)
    *
    * The array form evaluated in statement position (a boxed empty list, then in-place
    * pushes) but was the hole `expr:BLOCK-impure` anywhere else -- a ternary branch, an
    * argument; the object form wrote fields of a name that was never bound
    * (`setField:<k>:non-object`). Both fold to the one expression they denote:
    * `Expr.listE [a, b]` / `Expr.dictE [("k", a), ("j", b)]`, which under `.javascript`
    * allocate a boxed list / dict (`Dialect.boxesContainers`) whose reads are
    * `jsContainerField`. ECMA-262 §13.2.4.1 (ArrayAccumulation) and §13.2.5.4
    * (PropertyDefinitionEvaluation) evaluate the elements left to right, exactly as
    * `evalList`/`evalPairs` do; the temporary is the frontend's, so allocating it before
    * or after its elements is unobservable. A duplicate key keeps its first position and
    * takes the last value (`Stdlib.dictOfPairs`, §10.1.9 OrdinaryDefineOwnProperty).
    * NOT folded (the block keeps its old translation): an integer-like key (JS orders
    * those first, ascending, `Object.keys({b: 1, 2: 0})` is `["2", "b"]`), `__proto__`,
    * a computed or spread member, an accessor or method, an array push of anything but
    * one plain element. */
  def jsLiteral(b: Block): Option[ujson.Obj] = if (!jsLikeFile) None else {
    val ks = kidsOf(b).filterNot(_.isInstanceOf[Local])
    val tmpName = "_tmp_\\d+"
    def onTmp(n: AstNode, t: String): Boolean = n match {
      case i: Identifier => i.name == t
      case _             => false
    }
    ks.lastOption match {
      case Some(last: Identifier) if last.name.matches(tmpName) =>
        val t = last.name
        val body = ks.init
        val code = b.code.trim
        body match {
          // [a, b, ...]
          case (asg: Call) :: pushes
              if code.startsWith("[") && callName(asg) == "<operator>.assignment" &&
                 (kidsOf(asg) match {
                   case (i: Identifier) :: (f: Call) :: Nil =>
                     i.name == t && (callName(f) == "__ecma.Array.factory" ||
                       f.name == "__ecma.Array.factory") && kidsOf(f).forall(aidx(_) < 1)
                   case _ => false
                 }) =>
            val elems = pushes.map {
              // The synthesised push has an EMPTY call name; its callee is `_tmp_N.push`.
              case p: Call if kidsOf(p).exists(k => aidx(k) == -1 &&
                                 isOp(k, "<operator>.fieldAccess") && k.code == t + ".push") =>
                val pk = kidsOf(p)
                val recvOk = pk.find(aidx(_) == 0).exists(onTmp(_, t))
                val real = pk.filter(aidx(_) >= 1)
                if (recvOk && real.size == 1 && !isOp(real.head, "<operator>.spread")) Some(real.head)
                else None
              case _ => None
            }
            if (elems.forall(_.isDefined))
              Some(ujson.Obj("k" -> "listE", "items" -> ujson.Arr.from(elems.flatten.map(expr))))
            else None
          // {k: a, ...}
          case members if code.startsWith("{") =>
            val pairs = members.map {
              case a: Call if callName(a) == "<operator>.assignment" =>
                kidsOf(a) match {
                  case (fa: Call) :: v :: Nil if callName(fa) == "<operator>.fieldAccess" =>
                    kidsOf(fa) match {
                      case r :: (f: FieldIdentifier) :: Nil if onTmp(r, t) =>
                        val key = f.canonicalName
                        if (key.isEmpty || key == "__proto__" || key.forall(_.isDigit)) None
                        else Some((key, v))
                      case _ => None
                    }
                  case _ => None
                }
              case _ => None
            }
            if (pairs.forall(_.isDefined))
              Some(ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr.from(pairs.flatten.map {
                case (key, v) => ujson.Arr(ujson.Obj("k" -> "str", "v" -> key), expr(v))
              })))
            else None
          case _ => None
        }
      case _ => None
    }
  }

  def blockExpr(b: Block): ujson.Obj = {
    val ks = kidsOf(b).filterNot(_.isInstanceOf[Local])
    if (ks.isEmpty) hole("expr:empty-block")
    else if (jsLiteral(b).isDefined) jsLiteral(b).get
    else if (ctorAlloc(ks).isDefined) ctorAlloc(ks).get
    else {
      var subst = Map.empty[String, ujson.Value]
      var bad   = ""
      ks.init.foreach {
        case c: Call if callName(c) == "<operator>.assignment" =>
          kidsOf(c) match {
            case (i: Identifier) :: rhs :: Nil
                if i.name.matches("tmp\\d+") && pureExpr(rhs) =>
              subst += (i.name -> substNames(expr(rhs), subst))
            case (_: Identifier) :: rhs :: Nil => if (bad.isEmpty) bad = "expr:BLOCK-impure"
            case _                             => if (bad.isEmpty) bad = "expr:BLOCK-prelude"
          }
        // `tmp0 = <operator>.genExp` plus the loop that fills it: a generator expression,
        // which is lazy and has no Core representation at all.
        case n if n.isInstanceOf[Block] || n.isInstanceOf[ControlStructure] =>
          if (bad.isEmpty) bad = "expr:BLOCK-prelude"
        case _ => if (bad.isEmpty) bad = "expr:BLOCK-prelude"
      }
      val isGenExp = ks.exists(k => k.isInstanceOf[Call] &&
        k.asInstanceOf[Call].code.contains("<operator>.genExp"))
      // A comprehension that reached plain `expr` has nowhere to put its loop: the
      // prelude-aware positions (`valueOf`, `exprV`) lower it, this one can only name it.
      if (isGenExp) hole("expr:genExp")
      else if (comprehensionParts(b).isDefined) hole("expr:comprehension-position")
      else if (bad.nonEmpty) hole(bad)
      else substNames(expr(ks.last), subst) match {
        case o: ujson.Obj => o
        case _            => hole("expr:BLOCK")
      }
    }
  }

  /** A call whose callee is a *bound method held in a variable*.
    *
    * `with cm as x:` is lowered by pysrc2cpg to
    *
    *     manager_tmp0 = <cm>;  enter_tmp0 = manager_tmp0.__enter__
    *     exit_tmp0 = manager_tmp0.__exit__;  value_tmp0 = enter_tmp0()
    *     try: ... finally: __exit__()
    *
    * so the invocation carries no name — the callee is the temporary — while still
    * repeating the receiver at argument index 0, which is where the frontend always puts
    * the implicit `self`. Both halves of the method's identity are therefore present, just
    * split across two statements: the receiver on the call, the attribute name on the
    * assignment that produced the temporary. Rejoining them recovers the `mcall` exactly,
    * which is what makes `with` translatable rather than an unnamed call into nothing.
    *
    * The binding must name the *same* receiver the call passes, so this cannot mistake
    * `g = a.m; g()` for a call on some other object. */
  def boundMethodCall(c: Call, callee: Option[AstNode],
                      args: List[AstNode]): Option[ujson.Obj] =
    for {
      cal <- callee
      t   <- Option(cal).collect { case i: Identifier => i.name }
      // The receiver is where the Python frontend always puts it: argument index 0.
      r   <- c.astChildren.collect { case a: AstNode => a }.l
               .collectFirst { case i: Identifier if aidx(i) == 0 => i.name }
      // Two spellings, both grounded in this method's own CPG rather than assumed. The
      // frontend names the callee after the temporary for `__enter__` and after the
      // attribute itself for `__exit__`, so accept either — but only when the receiver
      // that the *binding* used is the receiver this call passes, or the attribute is one
      // this method is seen to read off that receiver. Neither can turn `g = a.m; g()`
      // into a call on some unrelated object.
      m   <- boundMethods.get(t).collect { case (br, bm) if br == r => bm }
               .orElse(if (attrsOf.getOrElse(r, Set.empty).contains(t)) Some(t) else None)
    } yield ujson.Obj("k" -> "mcall", "recv" -> ujson.Obj("k" -> "name", "v" -> r),
                      "m" -> mangleName(m, currentClass),
                      "args" -> argExprs(args.filterNot(isKeywordArg), args.filter(isKeywordArg)))

  // Keep Joern's primitive types at the operation site. A program-wide cLike
  // dialect cannot distinguish Java long, Go uint64 and C unsigned int.
  def numericFamily: String = {
    val f = currentFile.toLowerCase
    if (cppFile) "c"
    // The Kotlin source pipeline targets Kotlin/JVM, sharing JVM integer rules.
    else if (List(".java", ".kt", ".kts").exists(f.endsWith)) "java"
    else if (f.endsWith(".go")) "go"
    else if (List(".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx").exists(f.endsWith)) "js"
    else ""
  }

  def primitiveInt(ty: String): Option[String] = numericFamily match {
    case "c" =>
      // Enum layout needs target/compiler evidence, not a guessed int width.
      if (ty.replace("const ", "").replace("volatile ", "").trim.startsWith("enum")) None
      else resolveIntType(ty)
    case "java" => Map("byte" -> "i8", "short" -> "i16", "char" -> "u16",
                       "int" -> "i32", "long" -> "i64").get(ty.trim)
    case "go" =>
      val word = dataModel.toLowerCase match {
        case "lp64" | "llp64" => Some("64")
        case "ilp32" => Some("32")
        case _ => None
      }
      Map("int8" -> "i8", "uint8" -> "u8", "byte" -> "u8", "int16" -> "i16",
          "uint16" -> "u16", "int32" -> "i32", "rune" -> "i32", "uint32" -> "u32",
          "int64" -> "i64", "uint64" -> "u64").get(ty.trim).orElse {
        ty.trim match {
          case "int" => word.map("i" + _)
          case "uint" | "uintptr" => word.map("u" + _)
          case _ => None
        }
      }
    case _ => None
  }

  def unaryPlusIsIdentity(k: AstNode): Boolean =
    numericFamily == "c" && !currentFile.matches(".*\\.(cc|cpp|cxx|hh|hpp|hxx)$") &&
    (numericType(k).isDefined || Set("float", "double").contains(bareType(staticTypeOf(k))))

  def promoteInt(t: String): String =
    if (numericFamily != "go" && t.drop(1).toInt < 32) "i32" else t

  // c2cpg reports even 2147483648 as `int`. Literal type depends on its
  // magnitude, radix, suffix and target model (C 6.4.4.1 / C++ [lex.icon]).
  // Stop at an unknown candidate: skipping it could choose a different rank.
  def cIntegerLiteralType(code: String): Option[String] = {
    val pat = "(?i)(0x[0-9a-f]+|0b[01]+|0[0-7]*|[1-9][0-9]*)(u|l|ul|lu|ll|ull|llu)?".r
    code.trim.stripPrefix("-").stripPrefix("+").replace("'", "") match {
      case pat(digits, suffix0) =>
        val s = Option(suffix0).getOrElse("").toLowerCase
        val raw = digits.toLowerCase
        val radix = if (raw.startsWith("0x")) 16 else if (raw.startsWith("0b")) 2
                    else if (raw.startsWith("0")) 8 else 10
        val value = BigInt(if (radix == 16 || radix == 2) raw.drop(2) else raw, radix)
        val i32 = Some("i32"); val u32 = Some("u32")
        val i64 = Some("i64"); val u64 = Some("u64")
        val lng = modelInts.get("long"); val ulng = modelInts.get("unsignedlong")
        val candidates: List[Option[String]] = s match {
          case "" => if (radix == 10) List(i32, lng, i64) else List(i32, u32, lng, ulng, i64, u64)
          case "u" => List(u32, ulng, u64)
          case "l" => if (radix == 10) List(lng, i64) else List(lng, ulng, i64, u64)
          case "ul" | "lu" => List(ulng, u64)
          case "ll" => if (radix == 10) List(i64) else List(i64, u64)
          case "ull" | "llu" => List(u64)
          case _ => Nil
        }
        def choose(xs: List[Option[String]]): Option[String] = xs match {
          case Some(t) :: rest =>
            val bits = t.drop(1).toInt - (if (t.startsWith("i")) 1 else 0)
            if (value < (BigInt(1) << bits)) Some(t) else choose(rest)
          case _ => None
        }
        choose(candidates)
      case _ => None
    }
  }

  def commonInt(a: String, b: String): String = {
    val x = promoteInt(a); val y = promoteInt(b)
    if (x == y) x
    else if (x.drop(1).toInt > y.drop(1).toInt) x
    else if (y.drop(1).toInt > x.drop(1).toInt) y
    else "u" + x.drop(1) // equal width, unsigned wins (C usual arithmetic conversions)
  }

  // Go's untyped shift operand takes the type it would have without the shift.
  // That context can be a return, assignment, conversion, or a typed sibling.
  def goContextType(n: AstNode, depth: Int = 0): Option[String] =
    if (depth > 64) None else parentOf(n).flatMap {
      case _: Return => primitiveInt(currentReturnType)
      case c: Call if callName(c) == "<operator>.assignment" && kidsOf(c).size == 2 =>
        primitiveInt(staticTypeOf(kidsOf(c).head))
      case c: Call if callName(c) == "<operator>.cast" => primitiveInt(c.typeFullName)
      case c: Call if binops.contains(callName(c)) =>
        kidsOf(c).filterNot(_.id == n.id).filterNot(_.isInstanceOf[Literal])
          .flatMap(x => primitiveInt(staticTypeOf(x))).headOption.orElse(goContextType(c, depth + 1))
      case _ => None
    }

  def operationInt(op: String, a: AstNode, b: AstNode, depth: Int = 0): Option[String] = {
    val x = numericType(a, depth + 1); val y = numericType(b, depth + 1)
    if (Set("<<", ">>", ">>>").contains(op)) {
      if (numericFamily == "go" && a.isInstanceOf[Literal])
        parentOf(a).flatMap(goContextType(_)).orElse(x)
      else x.map(promoteInt)
    }
    else if (numericFamily == "go") {
      // Joern labels untyped integer literals `int`; Go converts them to the
      // other operand's type. The result type of += itself can also be `int`.
      if (a.isInstanceOf[Literal] && b.isInstanceOf[Literal])
        parentOf(a).flatMap(goContextType(_)).orElse(x)
      else if (b.isInstanceOf[Literal]) x
      else if (a.isInstanceOf[Literal]) y
      else for (l <- x; r <- y if l == r) yield l
    } else for (l <- x; r <- y) yield commonInt(l, r)
  }

  /** The value of a C (not C++) character constant in 0..127, whose value and type are
    * the same on every target that uses ASCII. */
  def cAsciiCharConstant(n: AstNode): Option[Long] = {
    val code = n.code.trim
    if (numericFamily != "c" || currentFile.matches(".*\\.(cc|cpp|cxx|hh|hpp|hxx)$") ||
        !n.isInstanceOf[Literal] || code.length < 3 || code.head != '\'' || code.last != '\'') None
    else charLiteralValue(code.substring(1, code.length - 1)).filter(v => v >= 0 && v <= 127)
  }

  /** `==`/`!=` on a plain `char` against a constant in 0..127 or another plain `char`.
    * Compared as `u8` the answer is C's whether `char` is signed or not. The comparison
    * itself truncates, which matters: a value stored into a `char` is not truncated at
    * the store (signedness unknown), so comparing it any wider gives wrong answers. */
  def charByteEquality(op: String, a: AstNode, b: AstNode): Boolean = {
    def plainChar(n: AstNode) = bareType(staticTypeOf(n)) == "char" ||
      (primitiveInt(staticTypeOf(n)).isEmpty && exprTypeFact(n).contains("char"))
    def ascii(n: AstNode) = cAsciiCharConstant(n).nonEmpty || (n.isInstanceOf[Literal] &&
      n.code.trim.matches("[0-9]+") && BigInt(n.code.trim) <= 127)
    numericFamily == "c" && (op == "==" || op == "!=") &&
      ((plainChar(a) && (ascii(b) || plainChar(b))) || (plainChar(b) && ascii(a)))
  }

  /** `==`/`!=` between an enum and an enum or an integer of at most 32 bits. Equality of
    * 32-bit patterns is the same whichever integer type the compiler picked for the enum,
    * so this is not offered for ordering or arithmetic, where the choice shows. */
  def enumEquality(op: String, a: AstNode, b: AstNode): Boolean = {
    def isEnum(n: AstNode) = exprTypeFact(n).contains("enum")
    def narrow(n: AstNode) = isEnum(n) ||
      numericType(n).exists(Set("i8", "u8", "i16", "u16", "i32", "u32").contains)
    numericFamily == "c" && (op == "==" || op == "!=") && (isEnum(a) || isEnum(b)) && narrow(a) && narrow(b)
  }

  def exprSite(n: AstNode): Option[(Int, String)] = n match {
    case e: Expression if numericFamily == "c" =>
      e.lineNumber.map(l => (l, e.code.replace("<unknown> ", "").replaceAll("\\s+", "")))
    case _ => None
  }

  def exprTypeFact(n: AstNode): Option[String] = exprSite(n).flatMap { case (line, code) =>
    exprTypeFacts.get((s"${Option(currentFile).getOrElse("")}:$line", code))
  }

  def numericType(n: AstNode, depth: Int = 0): Option[String] =
    structuralNumericType(n, depth)
      .orElse(exprTypeFact(n).filterNot(_.contains("*")).flatMap(primitiveInt))

  def structuralNumericType(n: AstNode, depth: Int): Option[String] = {
    if (depth > 64) None
    // C 6.4.4.4p10: a character constant has type `int`.
    else if (cAsciiCharConstant(n).nonEmpty) primitiveInt("int")
    else if (numericFamily == "c" && n.isInstanceOf[Literal] && n.code.trim.matches("[+-]?[0-9].*"))
      cIntegerLiteralType(n.code)
    else n match {
      // c2cpg often leaves the result ANY while both operand types are known.
      // Assignments yield the converted left-hand value, including in conditions
      // and nested arithmetic. Their operation's promoted type is not the result
      // type: `unsigned char x; x ^= y` still yields an unsigned char.
      case c: Call if numericFamily == "c" && kidsOf(c).nonEmpty &&
          (callName(c) == "<operator>.assignment" || augOps.contains(callName(c)) ||
           assignRightShiftOps.contains(callName(c)) || incrOps.contains(callName(c))) =>
        numericType(kidsOf(c).head, depth + 1)
      case c: Call if numericFamily == "c" && callName(c) == "<operator>.conditional" && kidsOf(c).size == 3 =>
        for (t <- numericType(kidsOf(c)(1), depth + 1); e <- numericType(kidsOf(c)(2), depth + 1))
          yield commonInt(t, e)
      case c: Call if binops.contains(callName(c)) && kidsOf(c).size == 2 &&
          Set("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>>").contains(binops(callName(c))) =>
        operationInt(binops(callName(c)), kidsOf(c)(0), kidsOf(c)(1), depth)
      case c: Call if rightShiftOps.contains(callName(c)) && kidsOf(c).size == 2 =>
        operationInt(">>", kidsOf(c)(0), kidsOf(c)(1), depth)
      case c: Call if unops.get(callName(c)).exists(op => op == "-" || op == "~") && kidsOf(c).size == 1 =>
        numericType(kidsOf(c).head, depth + 1).map(promoteInt)
      // C 6.5.3.3p5, 6.5.8p6, 6.5.9p3, 6.5.13p3, 6.5.14p3: relational, equality and logical
      // operators yield `int`, whatever their operands are.
      case c: Call if numericFamily == "c" && Set("<operator>.lessThan", "<operator>.lessEqualsThan",
          "<operator>.greaterThan", "<operator>.greaterEqualsThan", "<operator>.equals",
          "<operator>.notEquals", "<operator>.logicalAnd", "<operator>.logicalOr",
          "<operator>.logicalNot").contains(callName(c)) =>
        primitiveInt("int")
      case c: Call if numericFamily == "c" && callName(c) == "<operator>.plus" && kidsOf(c).size == 1 =>
        numericType(kidsOf(c).head, depth + 1).map(promoteInt)
      // C 6.5.6p9: the difference of two pointers has type `ptrdiff_t`.
      case c: Call if numericFamily == "c" && callName(c) == "<operator>.subtraction" && kidsOf(c).size == 2 &&
          kidsOf(c).forall(k => isPointerType(bareType(staticTypeOf(k))) || isCString(k)) =>
        modelInts.get("ptrdiff_t")
      // C 6.5.3.4p5: the result of `sizeof` has type `size_t`, whatever the operand; its
      // width is the data model's (`u64` under lp64), absent when no model is stated.
      case c: Call if numericFamily == "c" && callName(c) == "<operator>.sizeOf" =>
        modelInts.get("size_t")
      // A call to a function of this corpus has the callee's declared return type,
      // which c2cpg does not propagate to the call node when the definition lives in
      // another translation unit: `(a / gcd(a, b)) * b` was `numeric:unknown-type:*`
      // although `gcd` is right there with `unsigned long` in its signature.
      case c: Call if numericFamily == "c" && !c.methodFullName.startsWith("<operator>") &&
          primitiveInt(staticTypeOf(n)).isEmpty && methodByName.contains(c.methodFullName) =>
        primitiveInt(methodByName(c.methodFullName).methodReturn.typeFullName)
      // A C++ named constant has its declared type, which c2cpg leaves unknown when the
      // declaration is a class member or namespace variable (`cxxConstOf`).
      case i: Identifier if cppFile && primitiveInt(staticTypeOf(n)).isEmpty && cxxConstOf(i).isDefined =>
        cxxConstOf(i).map(_.t)
      case c: Call if cppFile && fieldOps.contains(callName(c)) && primitiveInt(staticTypeOf(n)).isEmpty &&
          cxxConstFieldOf(c).isDefined =>
        cxxConstFieldOf(c).map(_.t)
      case _ => primitiveInt(staticTypeOf(n))
    }
  }

  /** The operator for arithmetic on a byte cursor's `$off`. In C it needs a type (`ptrdiff_t`),
    * because an untyped `+` stops at run time. */
  def offsetOp(op: String): String = if (numericFamily == "c") "num:c:i64:" + op else op

  def typedBinop(op: String, a: AstNode, b: AstNode, ae: ujson.Obj, be: ujson.Obj): ujson.Obj = {
    val family = numericFamily
    val numeric = Set("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", ">>>", "<", "<=", ">", ">=", "==", "!=")
    val bitwise = Set("&", "|", "^", "<<", ">>", ">>>")
    val ty = if (family == "js" && bitwise.contains(op)) Some("i32")
             else if (Set("c", "java", "go").contains(family) && numeric.contains(op))
               operationInt(op, a, b).orElse(if (charByteEquality(op, a, b)) Some("u8")
                 else if (enumEquality(op, a, b)) Some("i32") else None)
             else None
    // Untyped constant arithmetic is arbitrary precision, including intermediates
    // outside int64. Fold it before applying any runtime width. These are constants
    // exported from the CPG, not numbers re-parsed from source text.
    val constants = if (family == "go" && ae("k").str == "int" && be("k").str == "int")
      scala.util.Try {
        def integer(v: ujson.Value): BigInt = v match {
          case ujson.Str(s) => BigInt(s)
          case ujson.Num(n) => BigInt(n.toLong)
          case _ => throw new IllegalArgumentException("not an integer literal")
        }
        val x = integer(ae("v")); val y = integer(be("v"))
        op match {
          case "+" => Some(x + y)
          case "-" => Some(x - y)
          case "*" => Some(x * y)
          case "/" if y != 0 => Some(x / y)
          case "%" if y != 0 => Some(x % y)
          case "&" => Some(x & y)
          case "|" => Some(x | y)
          case "^" => Some(x ^ y)
          case "<<" if y >= 0 && y <= 4096 => Some(x << y.toInt)
          case ">>" if y >= 0 && y <= 4096 => Some(x >> y.toInt)
          case _ => None
        }
      }.toOption.flatten else None
    if (constants.nonEmpty) return ujson.Obj("k" -> "int", "v" -> constants.get.toString)
    val code = if (currentFile.endsWith(".py") && op == "/") "py:/"
               else if (family == "js" && Set("+", "-", "*", "/", "%").contains(op)) "js:" + op
               else ty.map(t => s"num:$family:$t:$op").getOrElse(op)
    // Leave reference/string/float operations to their existing lowering. An
    // unresolved scalar arithmetic type must not silently become signed int32.
    val types = List(staticTypeOf(a), staticTypeOf(b)).map(bareType)
    // `==`/`!=` with a function or function pointer on either side compares addresses.
    // Joern often calls such a variable plain `void`, so ask clang.
    val pointer = types.exists(isPointerType) || (family == "c" && Set("==", "!=").contains(op) &&
      List(a, b).exists(k => k.isInstanceOf[MethodRef] || exprTypeFact(k).contains("fn*")))
    val nonInteger = types.exists(t => Set("float", "double", "float32", "float64",
      "string", "java.lang.String", "java.lang.Boolean", "boolean", "bool").contains(t))
    val referenceEquality = family != "c" && Set("==", "!=").contains(op) &&
      types.forall(t => t.nonEmpty && t != "ANY") && numericType(a).isEmpty && numericType(b).isEmpty
    if (Set("c", "java", "go").contains(family) && numeric.contains(op) &&
        ty.isEmpty && !pointer && !nonInteger && !referenceEquality) {
      // Ask the compiler next time about each operand that has no type.
      for (k <- List(a, b) if family == "c" && numericType(k).isEmpty;
           e <- List(k).collect { case e: Expression => e }; line <- e.lineNumber)
        factRequests += (("exprType", Option(currentFile).getOrElse(""), line, e.code))
      hole("numeric:unknown-type:" + op)
    }
    else ujson.Obj("k" -> "binop", "op" -> code, "a" -> ae, "b" -> be)
  }

  def typedUnop(op: String, a: AstNode, ae: ujson.Obj): ujson.Obj = {
    val ty = if (numericFamily == "js" && op == "~") Some("i32")
             else if (op == "~" || op == "-") numericType(a).map(promoteInt)
             else None
    val code = ty.map(t => s"num:$numericFamily:$t:$op").getOrElse(op)
    if (ty.isEmpty && Set("c", "java", "go").contains(numericFamily) &&
        Set("-", "~").contains(op) &&
        !Set("float", "double", "float32", "float64").contains(bareType(staticTypeOf(a))))
      hole("numeric:unknown-type:" + op)
    else ujson.Obj("k" -> "unop", "op" -> code, "a" -> ae)
  }

  def narrowAssignment(lhs: AstNode, e: ujson.Obj): ujson.Obj =
    numericType(lhs).map(t => ujson.Obj("k" -> "unop", "op" -> ("cast:" + t), "a" -> e)).getOrElse(e)

  // C 6.5.15 converts the selected arithmetic branch to the conditional's
  // common type before an enclosing return/cast/operator consumes it. Casting
  // only at the return is wrong for `(choose ? signedInt : unsignedInt)`
  // returned as uint64. Wrap the selected value, never evaluate both branches.
  def conditionalValue(c: Call, value: ujson.Obj): ujson.Obj =
    if (numericFamily == "c") numericType(c).map(t =>
      ujson.Obj("k" -> "unop", "op" -> ("cast:" + t), "a" -> value)).getOrElse(value)
    else value

  // JS/Java frontends can use either right-shift CPG name for >> and >>>. Read
  // only the token between the exact child expressions, never a substring of a
  // nested expression or a string literal. Ambiguous source shapes stay holes.
  def sourceRightShift(c: Call, assignment: Boolean = false): Option[String] = {
    if (!Set("js", "java").contains(numericFamily)) shiftRightOp(kidsOf(c).head)
    else {
      val ks = kidsOf(c); val code = c.code.trim
      val left = ks.head.code.trim; val right = ks(1).code.trim
      // Frontends can omit grouping parentheses from either child's code while
      // retaining them on the enclosing operator. Each candidate must still
      // account for BOTH complete child expressions; a token inside a child or
      // string literal cannot establish which operator the parent used.
      def unwrapped(text: String): Set[String] = {
        var t = text.trim
        var forms = Set(t)
        while (t.startsWith("(") && t.endsWith(")")) {
          t = t.substring(1, t.length - 1).trim
          forms += t
        }
        forms
      }
      val ls = unwrapped(left); val rs = unwrapped(right)
      val tokens = if (assignment) List(">>=" -> ">>", ">>>=" -> ">>>")
                   else List(">>" -> ">>", ">>>" -> ">>>")
      val matches = for {
        text <- unwrapped(code)
        i <- text.indices
        (token, op) <- tokens if text.startsWith(token, i)
        if unwrapped(text.substring(0, i)).exists(ls.contains)
        if unwrapped(text.substring(i + token.length)).exists(rs.contains)
      } yield op
      if (matches.size == 1) matches.headOption else None
    }
  }

  /** Which right-shift `a >> b` is, from the left operand's static type.
    *
    * `None` means the type is unrecovered (`ANY`, an opaque typedef), and then neither
    * `">>"` nor `">>>"` can be justified — 531 of `crypto/`'s 1,545 right shifts are in
    * that state. The caller turns it into `op:shiftRight:unknown-signedness`, which names
    * the missing *type* rather than pretending to a semantics.
    *
    * A `char*` operand cannot reach here (shifting a pointer is not C). */
  def shiftRightOp(lhs: AstNode): Option[String] =
    if (!cppFile) Some(">>")
    else {
      numericType(lhs).map(promoteInt).map(t => if (t.startsWith("u")) ">>>" else ">>")
    }

  /** One element of a brace initializer, classified.
    *
    * C gives an element three spellings and they are three different things:
    *
    *   `{ 1, 2, 3 }`               positional  — order *is* the meaning
    *   `{ .name = "x" }`           a **field** designator
    *   `{ [IDX] = v }`             an **index** designator — position is `IDX`, not the
    *                               element's place in the list
    *
    * Joern spells the two designated forms identically (an `<operator>.assignment` whose
    * left child is an Identifier), and only the source text separates them. The index
    * form must not be read positionally: `{ [3] = 7 }` is a four-element array whose
    * fourth entry is 7, and emitting `[7]` would be a one-element list with the wrong
    * value at the wrong place — the exact silent-wrong-answer failure mode. It gets its
    * own hole. */
  def initElement(n: AstNode): (String, Option[String], AstNode) = n match {
    case c: Call if callName(c) == "<operator>.assignment" && c.code.trim.startsWith(".") =>
      kidsOf(c) match {
        case (i: Identifier) :: v :: Nil => ("field", Some(i.name), v)
        case _                           => ("shape", None, n)
      }
    case c: Call if callName(c) == "<operator>.assignment" && c.code.trim.startsWith("[") =>
      ("index", None, n)
    case other => ("plain", None, other)
  }

  /** Shared by both `arrayInit` branches below: given a list of element VALUE nodes
    * (already unwrapped from any `Block`, or raw for a nested group -- `initElement`'s
    * own pattern match does not care which), classify and build `Expr.listE`/
    * `Expr.dictE`, or the matching hole. Extracted so `009-reduce-remaining-holes-4`
    * US3's nested-group path (below) reuses this exactly rather than duplicating it. */
  def classifyInitElements(vals: List[AstNode]): ujson.Obj = {
    val es = vals.map(initElement)
    val kinds = es.map(_._1).distinct
    if (kinds == List("plain"))
      ujson.Obj("k" -> "listE", "items" -> ujson.Arr.from(es.map(e => expr(e._3))))
    else if (kinds == List("field"))
      ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr.from(es.map { e =>
        ujson.Arr(ujson.Obj("k" -> "str", "v" -> e._2.get), expr(e._3))
      }))
    else if (kinds.contains("index")) hole("op:arrayInitializer:index-designator")
    else if (kinds.contains("shape")) hole("op:arrayInitializer:element-shape")
    else hole("op:arrayInitializer:mixed-designators")
  }

  /** `<operator>.arrayInitializer`, which is **three unrelated constructs** sharing a
    * name.
    *
    * 1. A brace initializer, `{ ... }`: each child is a BLOCK wrapping one element.
    *    - all-positional  -> `Expr.listE`. A C array is an ordered sequence of values and
    *      that is what `Val.list` is; `a[i]` already maps to `Expr.index`, so the reads
    *      work. (Writes do not: `Stmt.setIndex` on a `Val.list` is Core's known
    *      immutable-container hole, unchanged by this.)
    *    - all-field-designated -> `Expr.dictE` keyed by the field names. A struct literal
    *      is a finite map from field names to values, C copies structs by value, and
    *      `Dialect.fieldsOnDicts` makes `s.f` read it back. This is what makes the
    *      kernel's `static struct x foo = { .a = 1 }` tables mean something.
    *    - anything mixed, or an index designator anywhere -> a hole naming which.
    *
    * 2. `009-reduce-remaining-holes-4` US3: a NESTED group -- `{ {1,2,3}, {4,5,6} }`
    *    (array-of-array/array-of-struct), including a macro-expanded struct-literal row
    *    (`FUNCTION(...)`-style tables in `func.c`, confirmed live: their macro expansion
    *    still surfaces as a real `<operator>.arrayInitializer` AST node, only the source
    *    `.code` stays the macro-call text). Unlike (1), Joern does NOT Block-wrap these
    *    children -- confirmed live across 30+ sample sites in `alter.c`/`analyze.c`/
    *    `complete.c`/`date.c`/`func.c`, both the plain-literal-table shape research.md
    *    §3 predicted AND a macro-driven struct-row shape whose own elements are full
    *    subexpressions (a bit-OR of flags, a `MethodRef` function value, a pointer-
    *    arithmetic offset trick) -- so this branch reuses `classifyInitElements` directly
    *    on the RAW children (no unwrap), which sends each element through the SAME
    *    `expr()` this file already uses everywhere else (`MethodRef` -> `fnValue`, a
    *    binop -> `Expr.binop`, ...). A further-nested child (array-of-array-of-array) is
    *    itself an `<operator>.arrayInitializer` `Call`, which `expr()` already dispatches
    *    back through `arrayInit` (`callExpr`'s existing `<operator>.arrayInitializer`
    *    case) -- so arbitrary depth recurses with no new mechanism, per FR-003. An
    *    element `expr()` cannot translate gets ITS OWN honest, specifically-named hole
    *    (`expr()`'s own catch-all, `hole("expr:" + other.label)`) rather than the whole
    *    group falling back to the declarator's blanket label (spec.md Acceptance
    *    Scenario 3) -- confirmed safe live: `expr()` has no un-holed default case, so an
    *    unrecognized element can only ever produce a labeled hole, never a crash or a
    *    silent guess.
    *
    *    Requiring 2+ raw children before taking this branch is deliberate, not
    *    incidental: a SINGLE non-Block child is the one shape genuinely ambiguous
    *    between this nested case (a one-element brace group, `{0}`) and construct 3
    *    below (a bare declarator, whose lone child is the size) -- Joern gives both the
    *    identical AST shape, and this project does not guess between them. That
    *    ambiguity can only arise at the outermost, un-nested position: once already
    *    inside a confirmed multi-element nested group (i.e. already past this check),
    *    a lone-child SUB-node can only be a one-element group, never a declarator's
    *    size, so recursion through `expr()`/`arrayInit` resolves it correctly without
    *    re-checking.
    *
    * 3. An array **declarator**: `u8 buf[NH_KEY_WORDS]` arrives as an arrayInitializer
    *    whose single child is the *size*, in statement position. It is a declaration, not
    *    a value, and modelling it needs the size model this project does not have — so it
    *    keeps a hole, but under `op:arrayDecl:size`, which says what it actually is
    *    rather than filing it with the initializers it has nothing to do with. */
  def arrayInit(kids: List[AstNode]): ujson.Obj =
    if (kids.isEmpty) hole("op:arrayInitializer:zero-init")
    else if (kids.forall(_.isInstanceOf[Block])) {
      val inner = kids.map(b => kidsOf(b))
      if (!inner.forall(_.size == 1)) hole("op:arrayInitializer:element-shape")
      else classifyInitElements(inner.map(_.head))
    }
    else if (kids.size > 1) classifyInitElements(kids)
    else hole("op:arrayDecl:size")

  /** `010-reach-90pct-hole-free`: is `n` an EXPRESSION (not merely a bare
    * NAME) provably yielding a `Val.iref` -- the general form of the
    * "PROVABLY holding an interior pointer VALUE" question `ptrIrefNames`
    * itself only ever answered for a bare identifier/parameter. Every
    * consumption site that used to check `rawLocalOrParamName(n).map(localName)
    * .exists(ptrIrefNames.contains)` and then hand-build a `{k:"name",v:nm}`
    * JSON object now instead checks `isIrefExpr(n)` and, if true, simply calls
    * `expr(n)` -- sound because `derefIref`/`setDerefIref` (`Syntax.lean`)
    * both take an arbitrary `Expr`, not specifically a name, and `expr()`'s
    * own existing dispatch for EVERY shape this recognizes (a bare identifier,
    * an address-of-array/struct/field, ordinary `+`/`-` arithmetic, a ternary,
    * a pointer-to-pointer cast) already translates each one correctly on its
    * own terms -- there was never a Core-semantics reason this had to be a
    * bare name specifically, only that no consumption site had previously
    * asked the more general question.
    *
    * Recognizes, recursively:
    *   - a bare name already in `ptrIrefNames` (the original, narrower case);
    *   - `&expr` in one of the shapes `ptrIrefNames`'s OWN classifier already
    *     trusts (array/struct/field address-of);
    *   - `base + n` / `base - n` / `n + base`, `base` itself `isIrefExpr` and
    *     the OTHER operand confirmed NOT pointer-shaped (so a genuine pointer
    *     DIFFERENCE, an INTEGER in C, is never mistaken for a new pointer --
    *     the identical safeguard `classifyIrefAssignRhs` already relies on,
    *     applied here to an INLINE expression instead of an assignment's RHS);
    *   - `cond ? a : b`, BOTH branches `isIrefExpr` (Core already translates
    *     a ternary as an ordinary value-producing `cond` node -- see `expr`'s
    *     own `<operator>.conditional` case -- so nothing new is needed there,
    *     only the WIDER recognition that both of ITS branches are safe);
    *   - a pointer-to-pointer cast wrapping an `isIrefExpr` operand (the
    *     identical "cast is a transparent pass-through" reasoning
    *     `castOperandIsPointerShaped`'s own doc comment already argues for,
    *     applied to THIS narrower question instead of the general one). */
  def isIrefExpr(n: AstNode): Boolean = n match {
    case i: Identifier        => ptrIrefNames.contains(localName(i.name))
    case p: MethodParameterIn => ptrIrefNames.contains(localName(p.name))
    case c: Call if callName(c) == "<operator>.addressOf" =>
      kidsOf(c) match {
        case List(operand) =>
          boxedArrayIndexOperand(operand).isDefined ||
          boxedStructFieldOperand(operand).isDefined ||
          pointerStructFieldOperand(operand).isDefined ||
          boxedStructArrayIndexOperand(operand).isDefined ||
          pointerStructArrayIndexOperand(operand).isDefined
        case _ => false
      }
    case c: Call if callName(c) == "<operator>.addition" =>
      kidsOf(c) match {
        case List(a, b) =>
          (isIrefExpr(a) && !isPointerType(staticTypeOf(b))) ||
          (isIrefExpr(b) && !isPointerType(staticTypeOf(a)))
        case _ => false
      }
    case c: Call if callName(c) == "<operator>.subtraction" =>
      kidsOf(c) match {
        case List(a, b) => isIrefExpr(a) && !isPointerType(staticTypeOf(b))
        case _ => false
      }
    case c: Call if callName(c) == "<operator>.conditional" =>
      kidsOf(c) match {
        case List(_, t, e) => isIrefExpr(t) && isIrefExpr(e)
        case _ => false
      }
    case c: Call if callName(c) == "<operator>.cast" =>
      kidsOf(c) match {
        case List(_, operand) => isIrefExpr(operand)
        case _ => false
      }
    case _ => false
  }

  // `009-reduce-remaining-holes-4`: a cross-session bug report -- `p[i]`, `p` a
  // plain pointer PROVABLY holding an interior pointer VALUE directly
  // (`ptrIrefNames`), was falling all the way through to the generic `indexOps`
  // case below, which reads `p` as an ordinary VALUE via `expr(kids(0))` and
  // wraps it in a plain `Expr.index` -- but `Expr.index`'s own `evalExpr` case
  // has no arm for a `.iref` receiver at all (only `.list`/`.tuple`/`.dict`),
  // so at RUNTIME this silently hits Core's OWN internal `index:unsupported`
  // hole instead of the value `p[i]` actually names -- a function containing
  // this shape was STATICALLY exported with no hole marker anywhere (it "type-
  // checked" per this file's own ledger) while being WRONG the moment it
  // actually ran. Confirmed live, reproduced independently of any escape-
  // analysis question: `readAt(int *p, int j) { return p[j]; }`, called ONLY
  // as `readAt(&arr[1], 0)` -- a single, unambiguous, non-"mixed" escape --
  // exhibits the identical silent gap, so the fix belongs here, in `p[i]`'s
  // own translation, not in `nameEscapesSafely`'s escape-shape bookkeeping.
  // `p[i]` is exactly `*(p+i)` in C, and `applyBinop`'s `Val.iref + Val.int`
  // arm (proven sound, Story 5) already does exactly this arithmetic -- so this
  // reuses it verbatim rather than inventing anything new. Checked BEFORE the
  // boxed-array case just below (a `ptrIrefNames` name and a `boxedArrays` name
  // are never the same one).
  // `010-reach-90pct-hole-free`: generalized from a bare-name-only receiver
  // to `isIrefExpr` -- `(p+4)[i]`/`(cond ? a : b)[i]` now recognized too, via
  // `expr(kids(0))` rather than a hand-built name reference (`isIrefExpr`'s
  // own doc comment has the full reasoning).
  // `006-reduce-remaining-holes`, Story 5: `a[i]`, `a` a recognized boxed array
  // -- reads through the box (`irefIndex`+`derefIref`) rather than the ordinary
  // `Expr.index`/`Val.list` machinery, which a heap-boxed array does not use.
  // `009-reduce-remaining-holes-4`: `s.arr[i]`/`p->arr[i]` READ -- the PLAIN
  // (non-address-of) read-side counterpart of `structArrIref` (`callExpr`'s
  // own `<operator>.addressOf` case) and its write-side twin in `assignTo`,
  // same push. `c` here IS the index-access call itself, matching exactly how
  // `boxedArrayIndexOperand`/its own callers are invoked elsewhere.
  /** Shared index classification and construction. A byte cursor is read relative to its
    * position. Pointer/boxed accesses lower only the index through exprV; ordinary accesses
    * lower both operands and save the receiver before an effectful index, even when the
    * receiver is literal. Keep these existing context differences and temp order. */
  def indexRead(c: Call, kids: List[AstNode], preludeAware: Boolean): (List[ujson.Obj], ujson.Obj) = {
    val List(a, b) = kids
    rawLocalOrParamName(a).map(localName).filter(strCursorParams.contains) match {
      case Some(nm) =>
        val (pb, be) = if (preludeAware) exprV(b) else (Nil, expr(b))
        return (pb, ujson.Obj("k" -> "strByte", "a" -> ujson.Obj("k" -> "name", "v" -> nm),
          "b" -> ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                           "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")), "b" -> be)))
      case None =>
    }
    val interior = isIrefExpr(a)
    val arrayName = if (interior) None else rawLocalOrParamName(a).map(localName).filter(boxedArrays.contains)
    val member = if (interior || arrayName.isDefined) None
                 else boxedStructArrayIndexOperand(c).orElse(pointerStructArrayIndexOperand(c))
    val boxed = arrayName.isDefined || member.isDefined
    val index = member.map(_._3).getOrElse(b)
    def receiver: ujson.Obj = arrayName match {
      case Some(nm) => ujson.Obj("k" -> "name", "v" -> nm)
      case None => member match {
        case Some((nm, f, _)) =>
          ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> nm), "f" -> f)
        case None => expr(a)
      }
    }
    def value(ae: ujson.Value, be: ujson.Value): ujson.Obj =
      if (interior) ujson.Obj("k" -> "derefIref", "p" ->
        ujson.Obj("k" -> "binop", "op" -> "+", "a" -> ae, "b" -> be))
      else if (boxed) ujson.Obj("k" -> "derefIref", "p" ->
        ujson.Obj("k" -> "irefIndex", "a" -> ae, "i" -> be))
      else ujson.Obj("k" -> "index", "a" -> ae, "b" -> be)

    if (!preludeAware) (Nil, value(receiver, expr(index)))
    else if (interior || boxed) {
      val (pb, be) = exprV(index)
      (pb, value(receiver, be))
    } else {
      val (pa, ae) = exprV(a); val (pb, be) = exprV(b)
      if (pb.isEmpty) (pa, value(ae, be))
      else {
        val tmp = freshExprVTemp()
        (pa ++ List(ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> ae)) ++ pb,
          value(ujson.Obj("k" -> "name", "v" -> tmp), be))
      }
    }
  }

  /** These builders consume lowered operands; their callers retain dialect/shape gates
    * and decide which operands may have preludes. */
  def sliceValue(a: ujson.Value, lo: ujson.Value, hi: ujson.Value, st: ujson.Value): ujson.Obj =
    ujson.Obj("k" -> "slice", "a" -> a, "lo" -> lo, "hi" -> hi, "st" -> st)

  def displayValue(mfn: String, vals: List[ujson.Value]): ujson.Obj = mfn match {
    case "<operator>.listLiteral"  => ujson.Obj("k" -> "listE", "items" -> ujson.Arr.from(vals))
    case "<operator>.tupleLiteral" => ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr.from(vals))
    case _ => ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr.from(vals.map(v => ujson.Arr(v, ujson.Obj("k" -> "unit")))))
  }

  def relationValue(mfn: String, a: ujson.Value, b: ujson.Value): ujson.Obj = {
    val k = if (mfn == "<operator>.in" || mfn == "<operator>.notIn") "inOp" else "isOp"
    val neg = mfn == "<operator>.notIn" || mfn == "<operator>.isNot"
    ujson.Obj("k" -> k, "neg" -> neg, "a" -> a, "b" -> b)
  }

  def callExpr(c: Call): ujson.Obj = {
    val kids = callOperands(c)
    val mfn  = callName(c)
    // A `char*` is an address, not a string value. Core has one `Val.str` for Python's
    // `str` and C's `char*`, and its `+` concatenates while `<`/`>`/`==` compare contents
    // — all three are the wrong answer in C, where they are pointer arithmetic and
    // address comparison. This is the §12 lesson again: the constructs that *look* alike
    // across languages are the dangerous ones. So under a C-family dialect, an operand
    // with static `char*` evidence turns the whole operator into a hole.
    // A null CHECK (`z == NULL` / `z != NULL`) on a char* is exempted from the guard
    // just below: see `isNullLiteral`'s own doc comment for why it needs no address
    // semantics at all, unlike every other `cStringUnsafe` shape.
    val isNullCheck = (mfn == "<operator>.equals" || mfn == "<operator>.notEquals") &&
                       kids.exists(isNullLiteral)
    // `009-reduce-remaining-holes-4`: `z + n`/`z - n`/`n + z`, `z` a tracked byte
    // cursor (`strCursorParams`) -- C's own `z + n` is a NEW pointer value, `n`
    // positions past `z`'s CURRENT offset, which `Expr.strFrom` names exactly
    // (the substring from that position onward). SQLite's own extremely common
    // "compute a shifted view, give it a new name" idiom (`zTail = zStr + 10;`),
    // and reused directly by the local-cursor-variable seeding below (a local's
    // own defining assignment is translated by calling this same `expr()`
    // dispatch on its RHS, so `p = zStr + 10;` picks this up with no separate
    // mechanism). Checked BEFORE the general `cStringUnsafe` guard just below,
    // which would otherwise hole this unconditionally (both operands' types
    // still look like "a char* plus an int" to that check).
    if (cLikeFile && (mfn == "<operator>.addition" || mfn == "<operator>.subtraction") &&
             kids.size == 2 &&
             rawLocalOrParamName(kids(0)).map(localName).exists(strCursorParams.contains) &&
             !isCString(kids(1))) {
      val nm = rawLocalOrParamName(kids(0)).map(localName).get
      val op = if (mfn == "<operator>.addition") "+" else "-"
      ujson.Obj("k" -> "strFrom", "a" -> ujson.Obj("k" -> "name", "v" -> nm),
                "b" -> ujson.Obj("k" -> "binop", "op" -> offsetOp(op),
                                 "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")),
                                 "b" -> expr(kids(1))))
    }
    // `n + z` -- addition commutes; subtraction has no symmetric case (`n - z`
    // is not pointer arithmetic in C at all).
    else if (cLikeFile && mfn == "<operator>.addition" && kids.size == 2 &&
             rawLocalOrParamName(kids(1)).map(localName).exists(strCursorParams.contains) &&
             !isCString(kids(0))) {
      val nm = rawLocalOrParamName(kids(1)).map(localName).get
      ujson.Obj("k" -> "strFrom", "a" -> ujson.Obj("k" -> "name", "v" -> nm),
                "b" -> ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                                 "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")),
                                 "b" -> expr(kids(0))))
    }
    // `010-reach-90pct-hole-free`: `z - zOut` / `zIn < zTerm` / ... -- TWO
    // `ptrIrefNames`-tracked names (`Val.iref`, not `Val.str`), compared or
    // subtracted. Unlike the byte-cursor case just below, this needs NO static
    // same-base proof at all: `applyBinop` (`Semantics.lean`, from Story 5,
    // predating this push entirely) already has a same-OBJECT-checked runtime
    // case for every one of `-`/`<`/`<=`/`>`/`>=`/`==`/`!=` on two `Val.iref`
    // operands -- same ref succeeds (a plain integer/bool), cross-ref becomes a
    // DYNAMIC hole (`iref:cross-object`), never a wrong answer. So it is sound
    // to emit a PLAIN `Expr.binop` here unconditionally and let the semantics
    // decide at run time, exactly the same "push the check to where the real
    // objects are known" reasoning `==`/`!=` on two `Val.iref`s already relies
    // on unconditionally two cases below. Checked BEFORE the general
    // `cStringUnsafe` fallback, which would otherwise hole this outright the
    // moment BOTH operands happen to be `char*`/`u8*`-typed (`sqlite3VdbeMemTranslate`'s
    // own `z - zOut`, confirmed live -- `z`/`zOut` are `unsigned char*` locals
    // walking a freshly `boxArray`-allocated buffer, `ptrIrefNames`-tracked, not
    // `strCursorParams`-tracked, since a WRITE-target name is excluded from the
    // read-only string-cursor mechanism entirely (`derefWriteTarget`)).
    // `010-reach-90pct-hole-free`: generalized from "two bare tracked names" to
    // `isIrefExpr` on each side -- `applyBinop`'s own same-object dynamic check
    // cares only that BOTH runtime values are SOME `Val.iref`, never how each
    // one's own expression happens to be spelled, so `(p+4) - zOut`/`p == (cond
    // ? a : b)` are exactly as sound as the original bare-name-only case.
    else if (cLikeFile && kids.size == 2 &&
             Set("<operator>.subtraction", "<operator>.lessThan", "<operator>.lessEqualsThan",
                 "<operator>.greaterThan", "<operator>.greaterEqualsThan",
                 "<operator>.equals", "<operator>.notEquals").contains(mfn) &&
             isIrefExpr(kids(0)) && isIrefExpr(kids(1)))
      ujson.Obj("k" -> "binop", "op" -> binops(mfn), "a" -> expr(kids(0)), "b" -> expr(kids(1)))
    // `010-reach-90pct-hole-free` US4: `p < end` / `p == q` / ... -- TWO tracked
    // byte cursors, compared. Sound exactly when both provably measure offsets
    // into the SAME underlying string (`strCursorBase`'s own doc comment has the
    // full argument): the comparison then reduces to comparing their `$off`s
    // directly, the same way pointer arithmetic above already reduces to `$off`
    // arithmetic. Checked BEFORE the general `cStringUnsafe` fallback just below,
    // which would otherwise hole this unconditionally. A cursor compared against
    // anything OTHER than another same-base cursor (a literal, an unrelated
    // buffer, `isNullCheck`'s own case) is untouched by this branch and falls
    // through exactly as before.
    else if (cLikeFile && kids.size == 2 && cStringUnsafe.contains(mfn) && !isNullCheck &&
             rawLocalOrParamName(kids(0)).map(localName).exists(strCursorParams.contains) &&
             rawLocalOrParamName(kids(1)).map(localName).exists(strCursorParams.contains) &&
             {
               val nmA = rawLocalOrParamName(kids(0)).map(localName).get
               val nmB = rawLocalOrParamName(kids(1)).map(localName).get
               (strCursorBase.get(nmA), strCursorBase.get(nmB)) match {
                 case (Some(baseA), Some(baseB)) => baseA == baseB
                 case _ => false
               }
             }) {
      val nmA = rawLocalOrParamName(kids(0)).map(localName).get
      val nmB = rawLocalOrParamName(kids(1)).map(localName).get
      ujson.Obj("k" -> "binop", "op" -> offsetOp(binops(mfn)),
                "a" -> ujson.Obj("k" -> "name", "v" -> (nmA + "$off")),
                "b" -> ujson.Obj("k" -> "name", "v" -> (nmB + "$off")))
    }
    // Spec 011 W2: byte-pointer arithmetic and comparison through the element-typed
    // pointer operations (checked at run time) instead of a static refusal.
    else if (cLikeFile && kids.size == 2 && cStringUnsafe.contains(mfn) && !isNullCheck &&
             kids.exists(bytePtrExpr) && bytePointerOp(mfn, kids).isDefined)
      bytePointerOp(mfn, kids).get
    else if (cLikeFile && kids.size == 2 && kids.exists(isCString) &&
        cStringUnsafe.contains(mfn) && !isNullCheck)
      hole(cStringUnsafe(mfn))
    else if (binops.contains(mfn) && kids.size == 2)
      jvmEqualityExpr(binopFor(c), kids(0), kids(1), c.typeFullName)
        .getOrElse(typedBinop(binopFor(c), kids(0), kids(1), expr(kids(0)), expr(kids(1))))
    else if (rightShiftOps.contains(mfn) && kids.size == 2)
      sourceRightShift(c) match {
        case Some(op) => typedBinop(op, kids(0), kids(1), expr(kids(0)), expr(kids(1)))
        case None     => hole("op:shiftRight:unknown-signedness")
      }
    else if (unops.contains(mfn) && kids.size == 1)
      typedUnop(unops(mfn), kids(0), expr(kids(0)))
    // C 6.5.3.3: unary `+` is the integer promotion of an arithmetic operand, so its
    // value is the operand's value (`numericType` above gives it the promoted type).
    // Only for an operand whose arithmetic type is known: JavaScript `+x` is ToNumber
    // and C++ `+p`/`+lambda` are conversions, none of them the identity.
    else if (mfn == "<operator>.plus" && kids.size == 1 && unaryPlusIsIdentity(kids(0)))
      expr(kids(0))
    // `z[i]`, `z` a tracked byte cursor: `indexRead` reads at the cursor's current position.
    // Checked before the generic pointer case below.
    else if (indexOps.contains(mfn) && kids.size == 2 &&
             rawLocalOrParamName(kids(0)).map(localName).exists(strCursorParams.contains))
      indexRead(c, kids, preludeAware = false)._2
    // `011-reach-80pct-structural-rework` US1: `p[i]` on a pointer with no static provenance proof.
    else if (indexOps.contains(mfn) && kids.size == 2 && genericPointerIndex(kids(0)))
      ujson.Obj("k" -> "derefIref",
                "p" -> ujson.Obj("k" -> "irefIndex", "a" -> expr(kids(0)), "i" -> expr(kids(1))))
    else if (indexOps.contains(mfn) && kids.size == 2)
      indexRead(c, kids, preludeAware = false)._2
    // `xs[lo:hi:st]` -- Python only; other frontends spell slices differently or not
    // at all, and a JS `arr.slice(a, b)` is a METHOD call, not this operator.
    else if (mfn == "<operator>.slice")
      asSlice(c) match {
        case Some((recv, bounds)) if pyFile && bounds.size == 3 =>
          sliceValue(expr(recv), sliceBoundJson(bounds(0)), sliceBoundJson(bounds(1)), sliceBoundJson(bounds(2)))
        case Some(_) if pyFile => hole("op:slice-shape")
        case _                 => hole("op:slice:dialect")
      }
    else if (fieldOps.contains(mfn) && cppFile && cxxConstField(c).isDefined)
      cxxConstField(c).get
    // Kotlin `E.X`, an entry of an analysed enum: the entry's own value (`ktEnumEntryOf`).
    else if (ktFile && fieldOps.contains(mfn) && ktEnumEntryOf(c).isDefined)
      typeValue(ktEnumEntryOf(c).get)
    // Kotlin `s.length` / `xs.size`: properties of `kotlin.String` and of the collection
    // types, which the JVM compiles to the Java methods `length()` / `size()` (`ktProperty`).
    else if (ktFile && fieldOps.contains(mfn) && ktPropertyMethod(c).isDefined)
      ujson.Obj("k" -> "mcall", "recv" -> expr(ktSorted(c).head), "m" -> ktPropertyMethod(c).get,
                "args" -> ujson.Arr())
    else if (fieldOps.contains(mfn))
      resolvedRef(c).map(expr) getOrElse (asField(c) match {
        // `e.args`, `e.errno`, `e.__class__` on an `except ... as e` binding: the exception
        // is its class name here and carries no payload (library reference, `BaseException.args`).
        case Some((r, f)) if pyFile && isExcBinding(r) => hole("exception:payload:" + f)
        case Some((_, f)) if isPythonProperty(f) => hole("call:python-property-access")
        case Some((r, f)) => ujson.Obj("k" -> "field", "a" -> expr(r), "f" -> f)
        case None         => hole("op:fieldAccess-shape")
      })
    // Kotlin `x is T` / `x !is T` is a TYPE test, not Python's identity `is`: as `isOp`
    // it compared `x` with the class value `fnref T`, false for `"a" is String`. The
    // type is the call's TYP_REF (`t.code` keeps the `?` kotlin2cpg erases from type
    // names); which tests Core can decide, and which types stay named, is `ktTypeTest`'s.
    else if (ktFile && (mfn == "<operator>.is" || mfn == "<operator>.isNot"))
      ktSorted(c) match {
        // kotlin2cpg spells `!is` as `<operator>.is` too; the operator is read from the
        // text between the subject and the type (a search of the whole text would read
        // `a!! is T` as `!is`). A text that is not `<subject> is|!is <type>` is named.
        case (subjN: AstNode) :: (t: TypeRef) :: Nil
            if c.code.startsWith(subjN.code) && c.code.endsWith(t.code) &&
               c.code.length >= subjN.code.length + t.code.length &&
               Set("is", "!is")(c.code.drop(subjN.code.length).dropRight(t.code.length).trim) =>
          val neg = c.code.drop(subjN.code.length).dropRight(t.code.length).trim == "!is"
          if (mfn == "<operator>.isNot" && !neg) hole("op:is-type-test")
          else ktTypeTest(subjN, expr(subjN), pureNode(subjN), neg,
                          Some(t.typeFullName), t.code, "op:is-type-test", "op:is:unknown-type") match {
            case Right(e) => e
            case Left(label) => hole(label)
          }
        case _ => hole("op:is-type-test")
      }
    else if ((mfn == "<operator>.is" || mfn == "<operator>.isNot") && kids.size == 2)
      relationValue(mfn, expr(kids(0)), expr(kids(1)))
    else if ((mfn == "<operator>.in" || mfn == "<operator>.notIn") && kids.size == 2)
      relationValue(mfn, expr(kids(0)), expr(kids(1)))
    else if (mfn == "<operator>.conditional" && kids.size == 3)
      conditionalValue(c, ujson.Obj("k" -> "cond", "c" -> expr(kids(0)), "t" -> expr(kids(1)), "e" -> expr(kids(2))))
    else if (mfn == "<operator>.listLiteral" || mfn == "<operator>.tupleLiteral")
      displayValue(mfn, kids.map(expr))
    // Python Language Reference §6.2.7 (Set displays): "its elements are evaluated from
    // left to right and added to the set object"; the library reference (Set Types):
    // "A set object is an unordered collection of distinct hashable objects". Core has
    // no set value, so the model is a dict whose values are all `unit`: `in`, `len` and
    // iteration are the dict's own on its keys, `add`/`discard`/`remove` are
    // `Stdlib.method` arms, and `dictE` deduplicates keys (`Stdlib.dictOfPairs`), which
    // is the "distinct". `{}` is a DICT (§6.2.7) and never reaches this branch; the set
    // OPERATORS (`|`, `&`, `-`, `^`) still hole at the operator, on purpose.
    else if (pyFile && mfn == "<operator>.setLiteral" && kids.nonEmpty)
      displayValue(mfn, kids.map(expr))
    // Python Language Reference §6.11 (Boolean operations): `x and y` "first evaluates x;
    // if x is false, its value is returned; otherwise, y is evaluated and the resulting
    // value is returned" -- the operators "return the last evaluated argument", not a
    // bool. pysrc2cpg flattens `a and b and c` into ONE call with three operands, which
    // is why the two-operand branch below missed it. The grammar is left-recursive
    // (`and_test: and_test "and" not_test`), so the chain folds left; each `&&`/`||` is
    // Core's short-circuit VALUE operator under `Dialect.boolOpsAreValues`.
    else if ((mfn == "<operator>.logicalAnd" || mfn == "<operator>.logicalOr") && kids.size > 2)
      kids.map(expr).reduceLeft((a, b) =>
        ujson.Obj("k" -> "binop", "op" -> binops(mfn), "a" -> a, "b" -> b))
    else if (mfn == "<operator>.dictLiteral")
      // The Python frontend emits `{}` here and fills it with indexed stores; a
      // dictLiteral with children would be a shape we have not seen and must not guess at.
      (if (kids.isEmpty) ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr())
       else hole("op:dictLiteral-nonempty"))
    // `static_cast<uint8_t>(e)` — a **width conversion**, which Core does model.
    //
    // `Autoform/Lang/Core/Numeric.lean` already has `Width`/`IntType`/`IntType.wrap`, and
    // C++20 fixed the one thing that used to make this implementation-defined: conversion
    // to a narrower integer type is two's-complement truncation, which is exactly
    // `IntType.wrap`. So the cast becomes a unary operator `cast:u8` (see `applyUnop`),
    // and `static_cast<uint8_t>(300)` is `44` in Core as it is under `cc`.
    //
    // A **pointer** cast is a different thing wearing the same syntax and is not
    // collapsed into it: reinterpreting an address has no meaning in a language with no
    // addresses. `char` is excluded too — its signedness is implementation-defined — and
    // so is `double`, which is a rounding conversion rather than a truncation.
    //
    // Two refinements on top of that:
    //
    // * The target type is resolved **through typedefs** (`resolveIntType`). V8 spells
    //   almost every integer as a class-local `using` — `Address`, `Chunk`,
    //   `unsigned_type` — and reading only the surface name reported 128 casts as
    //   `opaque-type` when the CPG holds a declaration saying what they are. A chain that
    //   does not reach a fixed-width type still yields a hole; nothing gets a default.
    //
    // * A cast **to `void`** is a discarded-value expression. `(void)0` alone is 492 of
    //   the 939 casts in `src/base`, because it is what `DCHECK`, `USE` and friends expand
    //   to in a release build. `void` is an incomplete type: `(void)e` has *no value*, and
    //   no well-formed C++ program can read one from it. So the only thing to preserve is
    //   the evaluation of `e`, and the translation splits on whether there is anything to
    //   preserve:
    //
    //     - `e` **pure** (a literal, a name, a field or index read of one): nothing
    //       happens when it is evaluated, so the whole expression is `unit` — the one
    //       value Core has that stands for "no value". Nothing is dropped and nothing is
    //       invented. This is the `(void)0` case, and it matters that it is not `0`:
    //       Joern's macro lowering hands `(void)0` back in *argument* position (`DCHECK`'s
    //       expansion becomes a call with the discarded expression as its argument), and
    //       there `0` would be a number the source never produced.
    //     - `e` **impure** (a call, an assignment, an increment): the effects are the
    //       entire content of the statement and must survive, so the operand is emitted
    //       and the cast disappears. The value it yields is one C++ forbids anyone from
    //       reading, so nothing observes the difference — and the subexpressions inside it
    //       become visible to the ledger, which is why `op:and` and `cstr:pointer-arith`
    //       *rise* slightly here: those were previously hidden underneath a cast hole.
    //
    //   A cast to `void*` is not this; it is a pointer cast, and `isPointerType` sends it
    //   to the address hole.
    // Kotlin `x as T` / `x as? T` is a checked reference cast (it throws
    // ClassCastException, or yields null), not a C conversion: the C rules below read
    // the operand's spelling (`m[k] as T` has brackets, so it looked like an array
    // type) and labelled Kotlin casts `op:cast:pointer:int-to-pointer`. A named hole.
    else if (mfn == "<operator>.cast" && kids.size == 2 && kotlinFile) hole("op:cast:kotlin-as")
    else if (mfn == "<operator>.cast" && kids.size == 2) {
      val tty = staticTypeOf(kids(0))
      // `009-reduce-remaining-holes-4`: casting a FUNCTION REFERENCE to another
      // function-pointer-shaped type is an identity, for the same reason
      // `&function` already is (the `fnIdentity` case in `<operator>.addressOf`
      // above): Core's `Val.fn` has no pointer-depth or declared-signature
      // distinction to preserve across the cast, so re-spelling the type changes
      // nothing about the value. Checked BEFORE `castTargetIsPointer` below,
      // because what matters here is that the OPERAND names a real function, not
      // whether the target type's own surface syntax looks pointer-shaped (a
      // function-pointer TYPEDEF's own name usually does not -- see
      // `sqlite3_destructor_type`, below). Confirmed live: SQLite's own
      // `(sqlite3_destructor_type)sqlite3RowSetClear` (the `SQLITE_DYNAMIC` macro)
      // -- a real destructor function cast to its own registered-callback type.
      // `010-reach-90pct-hole-free`: NOT restricted to an in-program function --
      // confirmed live that this was over-conservative, copied from `fnPtrVars`'s
      // OWN external-function guard without actually needing it. That guard's own
      // doc comment states plainly that `fnValue` "happily represents" an
      // external/library function reference `today` -- its restriction is a
      // DIFFERENT, narrower concern specific to POINTERCALL rewriting (not
      // silently relabeling one hole shape as another, FR-004), not a soundness
      // limit on `Val.fn` itself. `expr`'s own `MethodRef` dispatch (`case m:
      // MethodRef => fnValue(m.methodFullName)`) is ALREADY unconditional -- so
      // `expr(kids(1))` below already produces the right value for an external
      // callee too, this case just needed to stop refusing to reach it. Confirmed
      // live: SQLite's own `(sqlite3_syscall_ptr)close` (`os_unix.c`'s `aSyscall[]`
      // table, overriding libc syscalls by name) -- `close` is never going to be
      // CALLED through Core's own interpreter here (the table is read as data by
      // SQLite's own VFS layer, not invoked via `Expr.call`), so an inert,
      // never-resolving `Val.fn "close"` is the honest, correct value, exactly as
      // safe as the in-program case already shipped. Two sibling macros at the
      // SAME cast target type, `SQLITE_STATIC`/`SQLITE_TRANSIENT`
      // (`(sqlite3_destructor_type)0`/`(sqlite3_destructor_type)-1`), are sentinel
      // INTEGER values, not function references -- they correctly fall through to
      // the unchanged logic below (landing on `op:cast:opaque-type`), since Core's
      // `Val.fn` has no "null function" or "special sentinel function" to
      // represent them as.
      kids(1) match {
        case mr: MethodRef => expr(kids(1))
        // `010-reach-90pct-hole-free`: an EXTERNAL function referenced by BARE
        // NAME, cast to a known function-pointer typedef -- confirmed live,
        // `os_unix.c`'s own `aSyscall[]` table, `(sqlite3_syscall_ptr)close`
        // (overriding libc syscalls by name for `sqlite3_vfs`'s own test-hook
        // mechanism). Joern never emits a `MethodRef` for a name it cannot
        // resolve to any known method -- an UNRESOLVED external function
        // reference is instead a plain `Identifier`, indistinguishable at the
        // node-type level from a real variable read. Two independent, narrow
        // conditions are both required before trusting it as a function name
        // rather than risking a real variable misread as one: the cast TARGET
        // type must be a known function-pointer typedef
        // (`functionPointerTypedefNames`, the exact same set `memberSizeofBytes`
        // already trusts for the identical typedef shape), AND the identifier's
        // own static type must be fully unresolved (`"ANY"` -- Joern found no
        // declaration for it as a variable either, exactly what an
        // unprototyped external function name looks like). A real local/global
        // variable of unknown type would be rare enough on its own, and this
        // file's own convention throughout is that `"ANY"` already means
        // "no evidence found," not "assume the best case" -- so requiring BOTH
        // signals together, rather than either alone, keeps this from ever
        // mistaking an actual variable for a function name.
        case i: Identifier if functionPointerTypedefNames.contains(bareType(tty)) &&
                               staticTypeOf(i) == "ANY" =>
          fnValue(i.name)
        case _ =>
          // `007-reduce-remaining-holes-2` US3: a pointer-to-pointer cast is a
          // transparent pass-through of the operand's own (already-correct)
          // translation -- see `castOperandIsPointerShaped`'s own doc comment for
          // why this is sound under Core's structural heap model. An operand that
          // is NOT confirmed pointer-shaped (most commonly an integer-to-pointer
          // cast, e.g. `(int*)0`) has no `Ref`/`iref` to pass through and gets its
          // own narrower, honestly-named hole instead of silently folding into the
          // identity translation.
          //
          // `009-reduce-remaining-holes-4`: `(T*)0` -- a typed null-pointer
          // constant, C's standard idiom for "no object of this type" -- is
          // checked FIRST: live-CPG-sampled at 369 of the corpus's own
          // `castTargetIsPointer` sites with a non-pointer-shaped operand, dwarfing
          // every other shape. `isNullLiteral` (widened earlier this session to
          // accept a bare `0`, not just the spelled-out `NULL`) is exactly the
          // right test: the value this cast produces is Core's own `Val.unit`
          // regardless of which pointer type it is spelled as, the same reasoning
          // `expr`'s own `NULL`-literal case already relies on.
          //
          // `castFieldOperandPointerShaped` covers the SECOND-largest shape (482
          // sites): a field/index-access operand whose OWN field type Joern could
          // not resolve, but the real struct source text confirms is already a
          // pointer (`(void*)pColDef->z`, `(u8*)pPage1->aData`) -- see that
          // function's own doc comment.
          if (castTargetIsPointer(kids(0), tty)) {
            if (isNullLiteral(kids(1))) ujson.Obj("k" -> "unit")
            // `011-reach-80pct-structural-rework` US1: a pointer cast between two scalar pointee types
            // of DIFFERENT sizes (`(int*)charBuf`, `(u8*)intArr`) is not the identity on an interior
            // pointer: it counts elements of the ORIGINAL array, so any later step, comparison or
            // dereference would be off by the size ratio. Hole rather than pass the pointer through.
            else if (reinterpretsScalarPointee(staticTypeOf(kids(1)), tty))
              hole("op:cast:pointer:reinterpret")
            else if (castOperandIsPointerShaped(kids(1)) || castFieldOperandPointerShaped(kids(1)))
              expr(kids(1))
            else if (sentinelPointerTarget(tty) && pointerSentinelLiteral(kids(1)).isDefined)
              intLit(pointerSentinelLiteral(kids(1)).get)
            else hole("op:cast:pointer:int-to-pointer")
          }
          else primitiveInt(tty) match {
            // Spec 011 T070: `(size_t)(char *)&((T *)0)->f`, the `offsetof` expansion, read
            // as an INTEGER is T's byte offset of `f`, a constant the C compiler gives
            // (`layout/sizeof.json` `offsets`). Only under an integer cast: as a pointer the
            // expression stays the `op:addressOf` hole it always was.
            case Some(w) if offsetofCast(w, kids(1)).isDefined => offsetofCast(w, kids(1)).get
            case Some(w) => ujson.Obj("k" -> "unop", "op" -> ("cast:" + w),
                                      "a" -> expr(kids(1)))
            case None =>
              if (bareType(tty) == "void")
                (if (pureExpr(kids(1))) ujson.Obj("k" -> "unit") else expr(kids(1)))
              // The width is known to be a function of the target and the target was
              // not stated. Distinct from `op:cast:scalar`, which is a missing
              // *model*, and from `op:cast:opaque-type`, which is a missing *type*:
              // this one is closed by naming a data model, not by a better frontend.
              else if (modelDependentNames.contains(bareType(tty)))
                hole("op:cast:model-dependent")
              else hole("op:cast:" + addrKind(tty))
          }
      }
    }
    // `&x`.
    //
    // This is the one place where the honest answer depends on what is being addressed,
    // because Core's object model already *is* a pointer model for objects and is not one
    // for anything else:
    //
    //   * `&obj` where `obj` has class type is the identity. A Core class instance is a
    //     `Val.ref` — a heap address — so the address of an object is the object's own
    //     value, and writing through the result mutates the same heap cell. Nothing is
    //     invented and nothing is lost. (What is *not* modelled, and was not before, is
    //     C++ value semantics for such an object: `Foo a = b;` copies in C++ and aliases
    //     in Core. That is a pre-existing Core gap, recorded here rather than introduced.)
    //
    //   * `&n` where `n` is a local number, or `&p` where `p` is a local pointer, needs a
    //     model of *the location of a variable*, which Core does not have. `003-box-
    //     address-taken-locals` closes this for the measured majority shape (a plain
    //     local/parameter, not an array or struct field): such an `n` is boxed into a
    //     single-field heap cell (`boxableName`/`boxedLocals`), and `&n` becomes the
    //     identity too, for exactly the same reason as the aggregate case just below --
    //     `n`'s own binding already holds the `Val.ref` once boxed.
    else if (mfn == "<operator>.addressOf" && kids.size == 1) {
      val ty   = staticTypeOf(kids(0))
      val kind = addrKind(ty)
      val nm   = kids(0) match { case i: Identifier => Some(i.name); case _ => None }
      // `&x` on an aggregate is the identity — see the long note below. When the type is
      // unrecovered, `x.f` elsewhere in the same method is proof of the same thing, and
      // `x->f` is proof of the opposite.
      val aggregate =
        isClassType(ty) ||
        (kind == "unknown-type" &&
         nm.exists(n => valueReceivers.contains(n) && !ptrReceivers.contains(n)))
      // Membership in the FINAL `boxedLocals`, not mere shape-eligibility: a name
      // eligible in shape at THIS site can still be excluded overall because some
      // OTHER address-of site of the same name feeds an external call.
      val boxed = boxableName(kids(0)).filter(boxedLocals.contains)
      // `004-function-pointer-tracking`: `&function` is ALSO an identity, for the
      // same reason the aggregate case above is: Core's `Val.fn` has no notion of
      // pointer depth distinguishing "the function" from "the address of the
      // function" (a C function already decays to its own address for calling
      // purposes), so `&add` is exactly what plain `add` already translates to
      // (`expr()`'s existing `MethodRef` case, `fnValue`). Found necessary, not
      // merely nice-to-have: without this, `op = &add;` still holes on `&add`
      // ITSELF even once `op`'s later `pointerCall` sites correctly resolve
      // (`fnPtrVars`) — and that hole aborts the function before any such call
      // site is ever reached, per Core's own hole-propagation semantics.
      // `010-reach-90pct-hole-free`: NOT restricted to an in-program function --
      // see the identical correction and its full reasoning at this same
      // `MethodRef` pattern in `<operator>.cast`'s own case just above. `fnValue`
      // (called via `expr(kids(0))` below, which reaches the SAME unconditional
      // `case m: MethodRef => fnValue(...)` in `expr`'s own dispatch) already
      // handles an external function reference correctly; only `fnIdentity`
      // itself was refusing to reach it.
      val fnIdentity = kids(0) match {
        case mr: MethodRef => true
        case _ => false
      }
      // `010-reach-90pct-hole-free` US3/US4: `&z[i]`, `z` a tracked byte cursor
      // (`strCursorParams`) -- C's own `&z[i]` IS `z + i`, a new pointer value,
      // exactly the shape `expr`'s own `<operator>.addition` dispatch already
      // produces via `Expr.strFrom` for the `z + i` spelling -- this is the SAME
      // operation reached through `&`+index syntax instead. Live-diagnosed to be
      // the DOMINANT real shape behind `op:addressOf:element:scalar`'s remaining
      // occurrences (837 of 1,549 `&arr[i]`-shaped sites have a bare-identifier
      // receiver, and sampling those found the overwhelming majority are exactly
      // this -- `&zOut[nSql*2+1]`, `&z[iOff]`, `&zSql[iOff]`, all `char*`/`u8*` --
      // not struct/array addressing at all). Checked FIRST, before the boxed-
      // array/struct cases below (a char* cursor and a boxed array/struct are
      // never the same name, so no ordering risk against those).
      val cursorAddrOf: Option[ujson.Obj] =
        asIndex(kids(0)).flatMap { case (recv, idx) =>
          rawLocalOrParamName(recv).map(localName).filter(strCursorParams.contains).map { nm =>
            ujson.Obj("k" -> "strFrom", "a" -> ujson.Obj("k" -> "name", "v" -> nm),
                      "b" -> ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                                       "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")),
                                       "b" -> expr(idx)))
          }
        }
      // `006-reduce-remaining-holes`, Story 5: `&a[i]`/`&s.f` once the receiver is
      // a recognized boxed array/struct -- checked FIRST, since `kids(0)` here is
      // an index/field access, not itself a `local`-shaped `addrShape`, so it
      // would otherwise fall straight through every case below to the generic
      // `op:addressOf:element`/`:field` hole.
      val arrIref = boxedArrayIndexOperand(kids(0))
      val structIref = boxedStructFieldOperand(kids(0)).orElse(pointerStructFieldOperand(kids(0)))
      // `009-reduce-remaining-holes-4`: `&s.arr[i]`/`&p->arr[i]` -- an
      // ARRAY-typed struct member, indexed. Checked alongside (not instead of)
      // the two above: `arrIref` needs a BARE name receiver, `structIref` needs
      // a scalar member, so neither can ever match this shape (a field access
      // wrapped in an index access) in the first place -- no ordering risk.
      val structArrIref = boxedStructArrayIndexOperand(kids(0)).orElse(pointerStructArrayIndexOperand(kids(0)))
      // `010-reach-90pct-hole-free` US3 (T024): the general CHAIN forms of the two
      // struct cases just above, tried only as a FALLBACK after them -- when the
      // base is a bare name, `structArrIref`/`structIref` already succeed and these
      // are never reached (zero risk to the two proven mechanisms); they only
      // engage for a base `pointerBaseExpr` alone can resolve (`&p->q->r`,
      // `&s.pField->arr[i]`, ...). Computed lazily (`lazy val`, not `val`) since
      // most addressOf sites never need them at all -- `structArrIref`/`structIref`
      // already cover the common bare-name case.
      lazy val chainArrIref = chainedStructArrayIndexOperand(kids(0))
      lazy val chainFieldIref = chainedStructFieldOperand(kids(0))
      if (cursorAddrOf.isDefined) {
        cursorAddrOf.get
      } else if (arrIref.isDefined) {
        val (arrName, idxNode) = arrIref.get
        ujson.Obj("k" -> "irefIndex", "a" -> ujson.Obj("k" -> "name", "v" -> arrName),
                  "i" -> expr(idxNode))
      } else if (structArrIref.isDefined) {
        val (structName, f, idxNode) = structArrIref.get
        ujson.Obj("k" -> "irefIndex",
                  "a" -> ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> structName), "f" -> f),
                  "i" -> expr(idxNode))
      } else if (structIref.isDefined) {
        val (structName, f) = structIref.get
        ujson.Obj("k" -> "irefField", "a" -> ujson.Obj("k" -> "name", "v" -> structName), "f" -> f)
      } else if (chainArrIref.isDefined) {
        val (baseJson, f, idxNode) = chainArrIref.get
        ujson.Obj("k" -> "irefIndex",
                  "a" -> ujson.Obj("k" -> "field", "a" -> baseJson, "f" -> f),
                  "i" -> expr(idxNode))
      } else if (chainFieldIref.isDefined) {
        val (baseJson, f) = chainFieldIref.get
        ujson.Obj("k" -> "irefField", "a" -> baseJson, "f" -> f)
      }
      else if (aggregate) expr(kids(0))
      else if (boxed.isDefined) boxRef(boxed.get)
      else if (fnIdentity) expr(kids(0))
      else {
        val k = if (kind == "unknown-type" && nm.exists(ptrReceivers.contains)) "pointer"
                else kind
        // `011-reach-80pct-structural-rework` US1: `&p[i]` with NO static provenance proof, `p` a
        // POINTER-typed expression and the element a scalar or pointer: pointer plus index. Every
        // more specific case above (cursor, boxed array/struct, chains) has already been tried.
        // `irefIndex` now accepts a bare array reference OR an interior pointer as its base and is
        // stuck (a dynamic hole) on anything else. Array-typed (not pointer-typed) receivers are
        // deliberately excluded: an unboxed global array has no run-time object to index.
        // The same fallback for `&recv->f` / `&s.f` (an `irefField` on the receiver's object
        // reference), and for an UNRESOLVED element/field type: the run-time dispatch never needs
        // the static type, only that the result is used as a pointer to a scalar or pointer cell;
        // if it is in fact an aggregate, a later field access on the resulting interior pointer is
        // stuck (a dynamic hole), never a wrong answer.
        val scalarish = k == "scalar" || k == "pointer" || k == "unknown-type"
        val genericElemAddr: Option[ujson.Obj] =
          if (addrShape(kids(0)) == "element" && scalarish)
            asIndex(kids(0)).flatMap { case (recv, idx) =>
              if (isPointerType(staticTypeOf(recv)) && pureNode(recv))
                Some(ujson.Obj("k" -> "irefIndex", "a" -> expr(recv), "i" -> expr(idx)))
              else None
            }
          else if (addrShape(kids(0)) == "field" && scalarish)
            asField(kids(0)).flatMap { case (recv, f) =>
              if (pureNode(recv)) Some(ujson.Obj("k" -> "irefField", "a" -> expr(recv), "f" -> f)) else None
            }
          else None
        genericElemAddr.getOrElse(hole("op:addressOf:" + addrShape(kids(0)) + ":" + k))
      }
    }
    // `*p`. The dual of the above, and the same split — but the *identity* half is
    // already covered, because Joern spells `(*p).f` as `indirectFieldAccess` and `p[i]`
    // as `indirectIndexAccess`, both of which are now mapped. What reaches here is a
    // dereference whose result is a *number* (or another pointer), which is exactly the
    // location model Core lacks -- UNLESS `p` is provably, for its whole lifetime in this
    // method, an alias of one specific boxed local (`ptrAliases`: `p = &n` is the ONLY
    // assignment to `p` anywhere in the method), in which case the dereference is exactly
    // a read of that local's box -- OR (Increment B) `p` is itself a parameter verified
    // closed (`closedOutParams`), in which case `p`'s own value already IS the caller's
    // ref and no alias indirection is needed at all.
    else if (mfn == "<operator>.indirection" && kids.size == 1) {
      val nm = rawLocalOrParamName(kids(0)).map(localName)
      // `006-reduce-remaining-holes`, Story 5: `*p`, `p` PROVABLY holding an
      // interior pointer VALUE for its whole lifetime (`ptrIrefNames`) -- `p`
      // itself is unboxed, so this reads straight through its own binding,
      // unlike the `ptrAliases`/`closedOutParams` box-field reads just below.
      //
      // `010-reach-90pct-hole-free`: generalized from a bare-name-only check
      // to `isIrefExpr` -- `*(p + n)`/`*(cond ? a : b)`/`*(SomeType*)p` (a
      // defensive cast wrapping any of the above) are now recognized too, not
      // just a bare tracked identifier. `expr(kids(0))` (not a hand-built
      // `{k:"name",...}`) is what actually makes this general: `derefIref`
      // (`Syntax.lean`) takes an arbitrary `Expr`, and `expr()`'s own dispatch
      // already correctly translates every one of these shapes on its own
      // terms (`isIrefExpr`'s own doc comment has the full argument).
      if (isIrefExpr(kids(0)))
        ujson.Obj("k" -> "derefIref", "p" -> expr(kids(0)))
      // `009-reduce-remaining-holes-4`: `*z`/`*(u8*)z`, `z` a tracked byte cursor
      // (`strCursorParams`) -- read the byte at `z`'s own current offset.
      // `rawNameThroughCast` (not the strict `nm` above) so a defensive cast
      // between the `*` and `z` (SQLite's own recurring `*(u8*)z` idiom) does not
      // hide the name from this check -- `strCursorParams` membership is exactly
      // as safe to recognize through a cast as `ptrIrefNames`/`ptrAliases` already
      // are left un-widened for, since a byte read does not depend on the cast's
      // target type the way an `iref` dereference's selector might.
      else if (rawNameThroughCast(kids(0)).map(localName).exists(strCursorParams.contains)) {
        val cnm = rawNameThroughCast(kids(0)).map(localName).get
        ujson.Obj("k" -> "strByte", "a" -> ujson.Obj("k" -> "name", "v" -> cnm),
                  "b" -> ujson.Obj("k" -> "name", "v" -> (cnm + "$off")))
      }
      else {
        val target = nm.flatMap(ptrAliases.get) orElse nm.filter(closedOutParams.contains)
        target.map(boxField).getOrElse(
          // `011-reach-80pct-structural-rework` US1: no static provenance proof, but the pointee is
          // a scalar/pointer: read through `derefIref`, which now accepts a scalar-box `ref` too.
          if (genericScalarPointer(kids(0))) ujson.Obj("k" -> "derefIref", "p" -> expr(kids(0)))
          else hole("op:indirection:" + addrKind(staticTypeOf(kids(0)))))
      }
    }
    // `++x` / `x++` in **expression** position. In statement position these are
    // `x = x ± 1` and are translated as such (see `stmt`); as an expression they also
    // have a value, and for the postfix forms that value is the *old* one. Core has no
    // way to sequence a write before a read inside an expression, so this is a hole —
    // and it is a different hole from the statement form, which is why the label says
    // `:value`.
    else if (incrOps.contains(mfn))
      hoistedIncrements.getOrElse(c.id, hole("op:" + opLabel(mfn) + ":value"))
    // `<operator>.alloc` with children is a **stack array declaration** (`char b[N]`),
    // not a `new`. Core has no arrays and no sizes, so it stays a hole — but under a
    // label that says which of the two it was, because they are not the same problem.
    // The childless form is C++ stack object construction and is handled as a whole
    // block by `ctorAlloc`; reaching it here means the block did not have that shape.
    //
    // The childless residue was measured rather than guessed at: in V8 `src/base` there
    // are 233 childless allocs, and **every single one** of the 83 that `ctorAlloc` does
    // not fold sits in the expected three-sibling block — the shape is fine. What is
    // missing is the class: the frontend emitted the constructor as `ANY.ANY:void()`,
    // with `code` literally `"ANY.ANY()"` and the temporary's type `ANY`. There is no
    // name, no argument, and no type anywhere in the node to recover one from, so this
    // cannot be closed from the CPG at all, and `op:alloc:ctor-shape` was the wrong name
    // for it: it pointed at a pattern-matching gap in this exporter when the gap is in
    // the C++ frontend's name resolution. The two are separated so the count says which.
    else if (mfn == "<operator>.alloc")
      hole(if (kids.nonEmpty) "op:alloc:array-decl"
           else if (inCtorShape(c)) "op:alloc:ctor-unresolved-class"
           else "op:alloc:ctor-shape")
    // JLS §10.6: an array initializer "creates a new array object" and its initializers
    // "are then executed from left to right"; arrays are objects (§4.3.1), so under
    // `.java` this is the boxed list literal -- identity, mutation, `length` as the
    // field read `.field` already answers for a boxed list.
    else if (mfn == "<operator>.arrayInitializer" && javaFile)
      ujson.Obj("k" -> "listE", "items" -> exprs(kids))
    else if (mfn == "<operator>.arrayInitializer") arrayInit(kids)
    else if (mfn == "<operator>.cast" && kids.size == 2 && javaFile) javaCast(kids)
    // `static_assert(cond)` / `static_assert(cond, "msg")`.
    //
    // This is the one construct in the C++ ledger that is genuinely *nothing* at run time,
    // and the argument has to be made carefully because "this has no effect" is how real
    // behaviour gets dropped.
    //
    // `static_assert` is a **declaration**, not a statement ([dcl.pre]). Its first operand
    // is required to be a constant expression contextually converted to `bool`, so it is
    // evaluated by the compiler and never by the program: it occupies no storage, emits no
    // code, and cannot contain a call to anything with a runtime effect, because a
    // constant expression may not. There are exactly two outcomes. If the condition is
    // false the program is **ill-formed** — `cc` refuses to produce a binary, so there is
    // no execution for Core to model and nothing to be faithful to. If it is true the
    // declaration contributes nothing whatever to the translated program. So for every
    // program that compiles — the only programs this pipeline claims to translate — the
    // declaration is observationally equal to the empty statement, and `unit` in
    // expression position (the frontend wraps it as one) is that.
    //
    // What *is* given up is stated plainly: Core will happily run a program whose
    // `static_assert` is false, where `cc` would reject it. That is a loss of *rejection*
    // power, not a change to the behaviour of any program that runs — the ledger is a
    // claim about executions, and this adds no execution that C++ would have run
    // differently.
    else if (mfn == "<operator>.staticAssert")
      ujson.Obj("k" -> "unit")
    // f-strings. Python only — see `pyFile`.
    else if (mfn == "<operator>.formatString" && pyFile) fstring(kids)
    // Template literals (JS/TS) and string templates (Kotlin): `jsTemplate`/`ktTemplate`.
    else if (mfn == "<operator>.formatString" && jsLikeFile) jsTemplate(kids)
    else if (mfn == "<operator>.formatString" && kotlinFile) ktTemplate(c, kids)
    // `004-function-pointer-tracking`: a call through a function-pointer-valued
    // variable Joern itself could not statically resolve (`<operator>.pointerCall`,
    // research.md §1). When the callee names a variable this method's own
    // `fnPtrVars` has proven, by a bounded whole-function single-assignment check,
    // holds exactly one known, non-capturing, in-program function -- rewrite the
    // WHOLE call to an ordinary direct call to that function, reusing the same
    // real-argument extraction (`aidx(_) >= 1`) every other call already uses. Any
    // callee this cannot prove safe (ambiguous, external, a struct field, an array
    // element, or the general shape) falls through to the unchanged generic hole
    // just below, exactly as today.
    else if (mfn == "<operator>.pointerCall") {
      val realArgs = kidsOf(c).filter(aidx(_) >= 1)
      val callee   = kidsOf(c).find(aidx(_) == -1)
      // `007-reduce-remaining-holes-2`: `(size_t)(expr)` -- an ordinary C-style
      // parenthesized cast to a typedef'd scalar type -- is frequently mis-parsed
      // by Joern's C frontend as a CALL to a "variable" whose name happens to be
      // the type name, with the cast's own operand as its sole argument (this
      // node, since `size_t` resolves to no known function). Live-CPG-sampled on
      // SQLite: 831 of 5,724 `pointerCall` sites are exactly this shape -- a
      // bare-identifier callee `resolveIntType` recognizes as a scalar type, with
      // exactly one real argument -- and every one of the sampled 15 is visibly a
      // cast in its own source text (`(size_t) (...)`), not a genuine
      // function-pointer call. Checked before the `004` function-pointer
      // resolution below: a real function is never itself the name of a
      // resolvable scalar type, so there is no collision risk. Reuses the exact
      // `cast:<width>` shape `<operator>.cast` already produces -- no new
      // `Expr`/`Val`.
      val functionalCastWidth: Option[String] = (callee, realArgs) match {
        case (Some(i: Identifier), List(_)) => resolveIntType(i.name)
        case _ => None
      }
      functionalCastWidth match {
        // `(size_t)(...)` is exactly how SQLite's `offsetof` fallback arrives here
        // (Joern sees no <stddef.h>), so the idiom is checked on this path too.
        case Some(w) if offsetofCast(w, realArgs.head).isDefined => offsetofCast(w, realArgs.head).get
        case Some(w) =>
          ujson.Obj("k" -> "unop", "op" -> ("cast:" + w), "a" -> expr(realArgs.head))
        case None =>
          // `004-function-pointer-tracking`: a call through a function-pointer-
          // valued variable Joern itself could not statically resolve (research.md
          // §1). When the callee names a variable this method's own `fnPtrVars`
          // has proven, by a bounded whole-function single-assignment check, holds
          // exactly one known, non-capturing, in-program function -- rewrite the
          // WHOLE call to an ordinary direct call to that function.
          //
          // Second, independent path: the callee is a STRUCT FIELD
          // (`p->xCellSize(...)`, this label's dominant real shape -- 396 of 592
          // raw sites measured live on SQLite, vs 122 identifier-shaped and the
          // rest smaller). `fieldFnTargets` proves the field-level analogue --
          // whole-PROGRAM single-VALUE rather than single-assignment-SITE, with
          // the struct/array-literal and whole-aggregate-copy exclusion
          // `riskyLiteralInitTypes` enforces (its own doc comment: a confirmed,
          // not hypothetical, silent-wrong-answer trap this session found and
          // closed before it could ship). Any callee neither path can prove safe
          // (ambiguous, external, an array element, or the general shape) falls
          // through to the unchanged generic hole just below, exactly as today.
          pointerCallCalleeVar(c).flatMap(fnPtrVars.get)
            .orElse(pointerCallCalleeField(c).flatMap(fieldFnTargets.get))
            .orElse(pointerCallCalleeVar(c).filterNot(anyFunctionBareName.contains)) match {
            case Some(target) => ujson.Obj("k" -> "call", "f" -> target, "args" -> exprs(realArgs))
            case None          => hole("op:" + opLabel(mfn))
          }
      }
    }
    // `005-sizeof-constant-folding`: `sizeof(expr)` and `sizeof(TypeName)` are
    // indistinguishable at this point -- confirmed against the CPG directly
    // (research.md §1): both produce a single child carrying the operand's type
    // directly, which `staticTypeOf` already reads correctly for either shape (a
    // bare type name like `"int"` is never also a real local's name, so the
    // `localTypes` lookup harmlessly falls through to the node's own type). Folds
    // to the literal byte count for a scalar, pointer, or (possibly
    // multi-dimensional) fixed-size array operand; every other shape -- an
    // aggregate, an opaque type, or a data-model-dependent type under an
    // unspecified model -- falls through to a hole, labelled with the exact same
    // taxonomy `<operator>.cast` already uses just above (research.md §5), not the
    // single generic `op:sizeOf`.
    //
    // Java has no `sizeof`: javasrc2cpg lowers an array's `arr.length` to this same
    // operator, and JLS §10.7 makes that the array's number of COMPONENTS, not a byte
    // count. The C fold below read the operand's `int[]` type through the data model
    // and emitted its byte size -- `NumberUtils.max(int[])` looped `j < 8`, and
    // `CharUtils.toString` tested `ch < 8` against a 128-entry table -- well-typed,
    // hole-free and silently wrong. Neither language has a byte-count `sizeof`, so
    // under `.java` and `.kt`/`.kts` every `sizeOf` is a named hole (a JVM array's
    // length is its component count either way); the C arm below is unchanged.
    else if (mfn == "<operator>.sizeOf" && (javaFile || kotlinFile)) hole("op:sizeOf:array-length")
    else if (mfn == "<operator>.sizeOf" && kids.size == 1) {
      // `010-reach-90pct-hole-free` US2: two real, live-CPG-confirmed shapes where
      // Joern's own type inference silently drops the operand's pointer-ness,
      // affecting 240 of 1,376 sizeof sites corpus-wide (17%) -- neither is a
      // fixture-only concern, both were found by sampling `op:sizeOf:object`'s
      // actual real occurrences (`sqlite3BitvecSet`, `statInit`, `attachFunc`, ...).
      //
      //   1. `sizeof(*p)`: Joern gives the DEREFERENCE expression itself a
      //      `typeFullName` of `"ANY"` even though `p`'s own pointer type is known
      //      -- resolved here by reading `p`'s type directly and stripping one
      //      level of pointer, rather than trusting the dereference node's own
      //      (unresolved) type.
      //   2. `sizeof(T *)` written with a bare type name (not a variable): the
      //      type-ref node's `typeFullName` AND `.code` both lose the trailing
      //      `*` -- it survives only in the ENCLOSING sizeof call's own `.code`
      //      (`"sizeof (Bitvec *)"`), the exact same "type survives only in
      //      surface syntax" quirk `castTargetIsPointer` already exists to catch
      //      for casts. Checked via the call's own code, not the operand's,
      //      since (unlike `castTargetIsPointer`'s cast target) the operand node
      //      here never carries the star at all.
      val operand = kids(0)
      val derefPointeeTy: Option[String] =
        if (isOp(operand, "<operator>.indirection")) kidsOf(operand) match {
          case List(q) =>
            val qty = bareType(staticTypeOf(q))
            if (isPointerType(qty)) Some(qty.dropRight(1)) else None
          case _ => None
        } else None
      val sizeofCallLooksLikePointer = c.code.trim.matches(""".*\*\s*\)$""")
      val ty = derefPointeeTy.getOrElse {
        val ty0 = staticTypeOf(operand)
        if (sizeofCallLooksLikePointer && !isPointerType(ty0)) bareType(ty0) + "*" else ty0
      }
      // `006-reduce-remaining-holes`, Story 4: a struct/union operand additionally
      // tries the aggregate layout resolver above; every other shape is unchanged
      // from `005`, and an aggregate whose layout does not resolve falls through
      // to the exact same `op:sizeOf:object` hole below it always has.
      //
      // `010-reach-90pct-hole-free`: a THIRD fallback -- `anonymousLocalArrayElementSizeofBytes`,
      // for a local declared with an inline, unnamed struct/union element
      // type (see that function's own doc comment) -- tried only after BOTH
      // the ordinary type-string path and the tag-named-aggregate path have
      // already failed, so it can only ADD resolving power, never change an
      // already-correct answer.
      // Spec 011 T068/T069: anything beyond a scalar, a pointer or a fixed array of them is
      // asked of the C compiler at this exact site (`oracleSizeof`), which also covers
      // `sizeof(arr)` for `T arr[] = {...}`, file-local typedefs and `sizeof(*p)`. The
      // exporter's own aggregate layout is kept as the fallback for sites the oracle has
      // not answered; when both answer and differ, the oracle wins and the disagreement
      // is recorded (it would mean the exporter's own layout was wrong).
      val plain = sizeofBytes(ty)
      if (plain.isEmpty && c2cpgFile && c.lineNumber.isDefined)
        factRequests += (("sizeof", Option(currentFile).getOrElse(""), c.lineNumber.get, c.code))
      if (plain.isEmpty && c2cpgFile && requestable(ty))
        typeFactRequests += (("sizeofType", Option(currentFile).getOrElse(""), ty.trim, ""))
      val own = plain.orElse(aggregateSizeofBytes(ty)).orElse(anonymousLocalArrayElementSizeofBytes(operand))
      // The site's own answer first; the type-keyed one only for an operand whose type
      // the frontend resolved to a plain name (a `sizeof` inside a macro expansion).
      val fromOracle = if (plain.isEmpty) oracleSizeof(c).orElse(oracleSizeofType(ty)) else None
      if (plain.isEmpty) {
        val site = (Option(currentFile).getOrElse(""), c.lineNumber.getOrElse(-1), c.code)
        (fromOracle, own.filter(_ => plain.isEmpty)) match {
          case (Some(o), Some(n)) if o != n =>
            layoutSiteOutcome(site) = "disagree"
            if (layoutDisagreements.size < 5000)
              layoutDisagreements += ujson.Obj("file" -> site._1, "line" -> site._2,
                                               "code" -> site._3, "oracle" -> o, "exporter" -> n)
          case (Some(_), Some(_)) => layoutSiteOutcome(site) = "agree"
          case (Some(_), None)    => layoutSiteOutcome(site) = "oracleOnly"
          case (None, Some(_))    => layoutSiteOutcome(site) = "exporterOnly"
          case (None, None)       => layoutSiteOutcome(site) = "neither"
        }
      }
      // The exporter's own AGGREGATE layout (`aggregateSizeofBytes`, the anonymous-array
      // path) is not used on its own: checked against the C compiler on the full SQLite
      // corpus it disagreed at 347 of 1,072 sites, and an independent compile with the
      // host's real headers sided with the compiler at every one it could check (research
      // §30). It now only confirms; a site the oracle cannot answer stays a hole.
      // `sizeofBytes` (scalars, pointers, fixed arrays of them) is unaffected.
      val trusted = plain.orElse(fromOracle)
      if (trusted.isEmpty && own.isDefined && c2cpgFile)
        hole("op:sizeOf:layout-unverified")
      else trusted.orElse(if (c2cpgFile) None else own) match {
        case Some(n) => intLit(n)
        case None =>
          if (modelDependentNames.contains(bareType(ty))) hole("op:sizeOf:model-dependent")
          else hole("op:sizeOf:" + addrKind(ty))
      }
    }
    // `"a" "b"` -- Python's implicit concatenation of ADJACENT string literals arrives as
    // `<operator>.stringExpressionList` over the parts (Lexical analysis § "String
    // literal concatenation": "Multiple adjacent string or bytes literals ... are allowed,
    // and their meaning is the same as their concatenation"). A plain literal part is its
    // decoded text; an f-string part (`"a" f"{x}"`, the same operator with a
    // `formatString` child) is `fstring`'s `str`-typed `+` chain -- `str()` is modelled
    // now (`Stdlib.strBuiltin`), so the concatenation is `+` over the parts. Any other
    // part shape keeps the hole, with a label that says which shape it was.
    else if (pyFile && mfn == "<operator>.stringExpressionList") {
      val parts: List[Option[ujson.Obj]] = kidsOf(c).map {
        case l: Literal => pyStringLit(l.code.trim).map(t => ujson.Obj("k" -> "str", "v" -> t))
        case fc: Call if callName(fc) == "<operator>.formatString" => Some(fstring(kidsOf(fc)))
        case _ => None
      }
      if (parts.nonEmpty && parts.forall(_.isDefined))
        parts.map(_.get).reduceLeft((a, b) => ujson.Obj("k" -> "binop", "op" -> "+", "a" -> a, "b" -> b))
      else hole("op:stringExpressionList:non-literal-part")
    }
    // TypeScript `x!` asserts a type; at run time it is `x`. JavaScript `void e` evaluates
    // `e` for its effect and is `undefined`; in expression position the operand must be
    // pure, because `expr` has no prelude to sequence it into (`exprV` does, below).
    else if (jsLikeFile && mfn == "<operator>.notNullAssert" && kids.size == 1)
      expr(kids(0))
    // `typeof e` -- ECMA-262 §13.5.3. jssrc2cpg names the unary operator
    // `<operator>.instanceOf` (one child); a binary `a instanceof B` has two children
    // and is the class-hierarchy question Core does not answer yet (§13.10.2
    // InstanceofOperator), so it keeps a hole under its own name.
    else if (jsLikeFile && mfn == "<operator>.instanceOf" && kids.size == 1)
      ujson.Obj("k" -> "unop", "op" -> "js:typeof", "a" -> expr(kids(0)))
    else if (jsLikeFile && mfn == "<operator>.instanceOf" && kids.size == 2)
      hole("op:instanceof:class-hierarchy")
    // `new X(...)` outside the block shape `ctorAlloc` folds: never a call to a function
    // named `<operator>.new` (which resolved to nothing and holed only at run time).
    else if (jsLikeFile && mfn == "<operator>.new")
      hole("op:new:unfolded")
    else if (jsLikeFile && mfn == "<operator>.void" && kids.size == 1)
      (if (pureNode(kids(0))) ujson.Obj("k" -> "unit") else hole("op:void:impure-operand"))
    // Kotlin `when (s) { ... }` and `a ?: b` where there is no prelude; see `ktWhenV`.
    else if (ktFile && mfn == "<operator>.when") ktWhenPure(c)
    else if (ktFile && mfn == "<operator>.elvis") ktElvisPure(c)
    else if (mfn.startsWith("<operator>"))
      hole("op:" + opLabel(mfn))
    // `import x` / `from p import x`: a binding, not a call. See `importValue`.
    // A *fourth* literal is the `as` alias: `import typing as t`, `from p import x as y`.
    // That shape was not matched at all, so all 492 aliased imports in Ansible fell
    // through to the generic call branch and emitted their two source fragments as
    // `import:operand` holes — 984 of the 1,199 in that label, for a construct that
    // differs from a plain import in one bit.
    else if (c.name == "import" && mfn == "<unknownFullName>" &&
             (kids match {
               case (_: Identifier) :: (_: Literal) :: (_: Literal) :: rest =>
                 rest.length <= 1 && rest.forall(_.isInstanceOf[Literal])
               case _ => false
             }))
      importValue(kids(1).asInstanceOf[Literal].code.trim,
                  kids(2).asInstanceOf[Literal].code.trim,
                  aliased = kids.length == 4)
    // Kotlin standard-library extensions with a Java-method meaning (`ktStdlibCall`).
    else if (ktFile && ktStdlibCall(c).isDefined) ktStdlibCall(c).get
    else {
      // A real call. Arguments are the children with argumentIndex >= 1; the callee sits
      // at -1 and the Python frontend repeats the receiver at 0.
      // Keyword arguments carry ARGUMENT_NAME and ARGUMENT_INDEX -1, which is also the
      // callee's index -- so they must be split off *before* the callee is chosen, or a
      // `**kwargs` could be mistaken for the thing being called.
      val kwArgs = kids.filter(isKeywordArg)
      val args   = kids.filter(k => aidx(k) >= 1 && !isKeywordArg(k))
      val callee = kids.filterNot(isKeywordArg).find(aidx(_) == -1).orElse(kids.headOption)
      // `@d def f` is `f = d(<function f>)` where `d` is the decorator expression's
      // VALUE in the defining scope (Language Reference §8.7). Joern names the call
      // after `d` and often resolves it to a definition; a static call would bypass a
      // rebound or decorated `d`. So the callee is read as a value, exactly as written.
      val decoratorCallee: Option[ujson.Obj] =
        if (pyFile && kwArgs.isEmpty && args.size == 1 && c.name.nonEmpty &&
            isAppliedDecoratorOperand(args.head))
          callee.collect { case i: Identifier => expr(i) }
        else None
      val valueCallee = decoratorCallee.orElse(pythonValueCallee(c))
      // Construction: Joern resolves `Cls(...)` to `...Cls.__init__` while keeping the
      // call's name as the class. An explicit `super().__init__(...)` keeps name
      // `__init__` and is a method call, not an allocation.
      val ctor: Option[String] =
        // Python's type recovery can attach `Held..__init__` to the unnamed
        // calls of a saved context-manager method. An empty call name is not a
        // constructor; let boundMethodCall recover its receiver and method.
        if (mfn.endsWith(".__init__") && c.name.nonEmpty && c.name != "__init__") Some(c.name)
        else callee match {
          case Some(i: Identifier) if classNames.contains(i.name) && i.name == c.name => Some(i.name)
          case _                                                                      => None
        }
      // `Cls.<fakeNew>(args)` — the frontend's spelling of allocation inside the metaclass
      // machinery. The receiver at index 0 is the TYPE_REF, so the real arguments start at
      // 1 exactly as for any other call.
      val fakeNew: Option[String] = callee.flatMap(asField).collect {
        case (t: TypeRef, "<fakeNew>") => t.typeFullName.stripSuffix("<meta>").split('.').last
      }
      // `Cls.<body>()` — evaluating a class body *produces the class object*. This is the
      // one shape where an empty call name meant something we can say exactly.
      val classBody: Option[String] = callee.collect {
        case m: MethodRef if m.methodFullName.endsWith(".<body>") =>
          m.methodFullName.stripSuffix(".<body>")
      }
      if (valueCallee.isDefined)
        ujson.Obj("k" -> "callV", "f" -> valueCallee.get, "args" -> argExprs(args, kwArgs))
      else if (fakeNew.isDefined)
        ujson.Obj("k" -> "alloc", "cls" -> fakeNew.get, "args" -> argExprs(args, kwArgs))
      else if (classBody.isDefined) typeValue(classBody.get + "<meta>")
      else ctor match {
        case Some(cls) => ujson.Obj("k" -> "alloc", "cls" -> cls, "args" -> argExprs(args, kwArgs))
        case None if javaReceiver(c).isDefined =>
          ujson.Obj("k" -> "mcall", "recv" -> expr(javaReceiver(c).get), "m" -> c.name,
                    "args" -> argExprs(args, kwArgs))
        case None =>
          callee.flatMap(asField) match {
            // `e.lower()`, `e.with_traceback(tb)` on an `except ... as e` binding: the
            // binding holds the exception's CLASS NAME (a `str` in Core), so a method call
            // on it would run a `str` method on the name -- `"KeyError".lower()` where
            // CPython raises AttributeError. A payload hole, like `e.args` and `str(e)`.
            case Some((recv, m)) if pyFile && isExcBinding(recv) =>
              hole("exception:payload:" + m)
            case Some((recv, m)) =>
              ujson.Obj("k" -> "mcall", "recv" -> expr(recv), "m" -> m,
                        "args" -> argExprs(args, kwArgs))
            // Only a call the frontend left *unnamed* can be one of these; a named call
            // already says what it invokes, and rerouting it on a name coincidence would
            // be a guess.
            case None => (if (c.name.isEmpty) boundMethodCall(c, callee, args) else None)
              .getOrElse {
              // A call with no callee name. `Expr.call` is *by name*; a callee that is
              // itself COMPUTED -- `f(x)(y)`, `d["k"](3)`, `make()(v)` -- is applied as a
              // VALUE through `Expr.callValue`, which dispatches on what the callee
              // evaluates to and holes (`call:value:not-callable`) at run time on anything
              // that is not a function, closure or boxed function object. Emitting
              // `call ""` (as this once did) was worse than either: it type-checked,
              // counted as translated, and resolved to nothing. Only a callee that is a
              // `Call` node is lowered this way: a bare identifier already reaches the
              // named `call` path above, a field read is an `mcall`, and any other
              // callee shape stays the hole that says which shape it was.
              if (c.name.isEmpty)
                callee match {
                  case Some(cl: Call) =>
                    ujson.Obj("k" -> "callV", "f" -> expr(cl), "args" -> argExprs(args, kwArgs))
                  case _ => hole("call:no-callee-name")
                }
              // Joern often resolves the callee to a method of this program. Emitting that
              // `fullName` rather than the short name is what makes `_wrapper` in
              // `_cached.py` distinguishable from `_wrapper` in `_cachedmethod.py`:
              // `Ctx.resolve` matches the full name exactly, where its short-name fallback
              // needs a *unique* suffix and so resolved neither.
              // JavaScript: the frontend lowers `[a, b]` to `__ecma.Array.factory()`
              // followed by `.push(a)`, `.push(b)`. The factory is an empty array
              // literal, which boxes under `.javascript` (`Dialect.boxesContainers`), and
              // the pushes are then in-place mutations of that one object -- exactly the
              // aliasing this construct was previously refused for. A factory call WITH
              // arguments (`Array(3)`, `Array.of(...)`) is a different constructor and is
              // left to the ordinary path.
              else if ((mfn == "__ecma.Array.factory" || c.name == "__ecma.Array.factory") &&
                       args.isEmpty && kwArgs.isEmpty)
                ujson.Obj("k" -> "listE", "items" -> ujson.Arr())
              else if (methodByName.contains(mfn))
                // `011-reach-80pct-structural-rework` US1: a NULL literal passed where the callee's
                // parameter is a POINTER must be the null pointer value (`Val.unit`), the same value
                // the callee's own `if (p)` / `p != 0` tests compare against -- passing the integer
                // `0` made `p != unit` true and sent the callee down its non-null path. (Masked
                // before because a callee that writes through `p` was a static hole anyway.) `args`
                // is already 1-indexed by `aidx` (the receiver, index 0, is excluded and handled
                // separately by `namedCallReceiver`), so `i + 1` lines up with `pp.index` unshifted.
                ujson.Obj("k" -> "call", "f" -> mangledFullName(mfn),
                          "args" -> ujson.Arr.from(namedCallReceiver(c).toList.map(expr) ++
                            args.zipWithIndex.map { case (a, i) =>
                              if (isNullPointerLiteral(a) &&
                                  methodByName(mfn).parameter.l.exists(pp => pp.index == i + 1 && isPointerType(pp.typeFullName)))
                                ujson.Obj("k" -> "unit")
                              else argExpr(a)
                            } ++ kwArgs.map { a =>
                              argName(a) match {
                                case Some("<keyword_dict>") => ujson.Obj("k" -> "dstarred", "a" -> expr(a))
                                case Some(k)                => ujson.Obj("k" -> "kwargE", "n" -> k, "a" -> expr(a))
                                case None                   => expr(a)
                              }
                            }))
              // `str(e)` / `repr(e)` / `format(e)` on an `except ... as e` binding is the
              // exception's MESSAGE, which Core does not carry: a payload hole, not the
              // class name masquerading as a message.
              else if (pyFile && Set("str", "repr", "format").contains(c.name) &&
                       args.headOption.exists(isExcBinding))
                hole("exception:payload:" + c.name)
              // `isinstance(e, T)` on a binding is the handler test itself (reference
              // §8.4.1): `T` a builtin or corpus exception class -> membership of the
              // class name in `T`'s closure; anything else stays a hole.
              else if (pyFile && c.name == "isinstance" && args.size == 2 && isExcBinding(args(0)))
                (args(1), pythonHandlers(currentFile)) match {
                  case (t: Identifier, Some(info))
                      if excBasesOf(info).contains(t.name) || isCorpusException(t.name, excBasesOf(info)) =>
                    ujson.Obj("k" -> "inOp", "neg" -> false, "a" -> expr(args(0)),
                      "b" -> ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr.from(
                        acceptedFor(List(t.name), info).map(n => ujson.Obj("k" -> "str", "v" -> n)))))
                  case _ => hole("exception:isinstance-type")
                }
              else ujson.Obj("k" -> "call", "f" -> c.name, "args" -> argExprs(args, kwArgs))
            }
          }
      }
    }
  }

  // ---- statements -----------------------------------------------------------
  // `seqOf` (below) and `moduleObjectsInit`'s fold build a right-nested
  // `{"k":"seq","a":...,"b":...}` chain, one level per statement, mirroring Lean's
  // binary `Stmt.seq` constructor exactly (`render_lean.py` reads this shape 1:1). For a
  // long flat statement list that chain is deep enough that `ujson`'s own recursive
  // `Value.transform` -- third-party library code, not ours -- overflows the JVM stack
  // writing it out: confirmed live, a 3,000-statement chain crashes entirely inside
  // `upickle.core.RenderUtils`/`ujson.AstTransformer`, with zero frames in this file's
  // own code (research.md item 1). `maxSeqChainLen`/`seqChainCompactThreshold` are
  // declared near the top of the compilation session (search "seqChainCompactThreshold"), not here, so
  // that `moduleObjectsInit` (defined earlier in this file, and also updating
  // `maxSeqChainLen`) is a backward reference to it rather than a forward one.

  def seqOf(xs: List[ujson.Obj]): ujson.Obj = {
    if (xs.length > maxSeqChainLen) maxSeqChainLen = xs.length
    if (xs.isEmpty) skip
    else {
      // An explicit right-to-left loop, not `reduceRight`: this is the "iterative
      // sequence writer" -- it builds the exact same right-nested chain `reduceRight`
      // did, but with a JVM-stack cost that is O(1) in `xs.length` by construction,
      // rather than relying on `reduceRight`'s own (unverified, in this planning
      // environment) stack behavior for long lists.
      val arr = xs.toArray
      var acc: ujson.Obj = arr(arr.length - 1)
      var i = arr.length - 2
      while (i >= 0) {
        acc = ujson.Obj("k" -> "seq", "a" -> arr(i), "b" -> acc)
        i -= 1
      }
      acc
    }
  }

  /** A Python comprehension, as pysrc2cpg lowers it.
    *
    * `[e for x in xs if p]` arrives as a BLOCK of exactly three statements:
    *
    *     tmp0 = <operator>.listLiteral()        -- the container, empty
    *     { iter = xs.__iter__(); while ...: x = iter.__next__(); if p: tmp0.append(e) }
    *     tmp0                                   -- the value
    *
    * A dict comprehension initialises with `<operator>.dictLiteral` and fills by indexed
    * store, a set comprehension with `<operator>.setLiteral` and `.add`, a generator
    * expression with `<operator>.genExp`. The middle statement is the ordinary `for`
    * lowering `forPattern` already recovers (with an `if` around the body per filter),
    * so the whole thing is one assignment, one loop and one read -- every piece of which
    * Core has. Returns the temporary's name, the container kind and the loop node. */
  def comprehensionParts(b: Block): Option[(String, String, AstNode)] = {
    val ks = kidsOf(b).filterNot(_.isInstanceOf[Local])
    ks match {
      case (init: Call) :: loop :: (out: Identifier) :: Nil
          if callName(init) == "<operator>.assignment" &&
             (loop.isInstanceOf[Block] || loop.isInstanceOf[ControlStructure]) =>
        kidsOf(init) match {
          case (t: Identifier) :: (rhs: Call) :: Nil if t.name == out.name =>
            val kind = callName(rhs) match {
              case "<operator>.listLiteral" if kidsOf(rhs).isEmpty => Some("list")
              case "<operator>.dictLiteral" if kidsOf(rhs).isEmpty => Some("dict")
              case "<operator>.setLiteral"  if kidsOf(rhs).isEmpty => Some("set")
              case n if n == "<operator>.genExp" || rhs.code.contains("<operator>.genExp") => Some("gen")
              case _ => None
            }
            kind.map(k => (t.name, k, loop))
          case _ => None
        }
      case _ => None
    }
  }

  /** The names a rendered term reads. */
  def jsonNames(v: ujson.Value): Set[String] = v match {
    case o: ujson.Obj if o.value.get("k").exists(_.str == "name") => Set(o("v").str)
    case o: ujson.Obj => o.value.values.flatMap(jsonNames).toSet
    case a: ujson.Arr => a.value.flatMap(jsonNames).toSet
    case _            => Set.empty
  }

  /** A rendered `seq` chain as a flat list, for scanning a loop body statement by statement. */
  def seqStmts(v: ujson.Value): List[ujson.Obj] = v match {
    case o: ujson.Obj if o.value.get("k").exists(_.str == "seq") => seqStmts(o("a")) ++ seqStmts(o("b"))
    case o: ujson.Obj => List(o)
    case _            => Nil
  }

  /** The synthetic spelling of a comprehension variable: `$comp$x`. No source language can
    * write `$` in an identifier here, so it can shadow nothing and be read by nothing
    * outside the comprehension -- which is exactly Python 3's scoping rule for it. */
  def compName(x: String): String = "$comp$" + x

  /** Rename every read of, and every `assign` to, a name in `bound`. `substNames` renames
    * reads only; a destructured target (`for k, v in pairs`) is bound by `assign`s the
    * frontend emits after `__next__`, and those have to move with the loop variable. */
  def renameBound(v: ujson.Value, bound: Set[String]): ujson.Value = v match {
    case o: ujson.Obj if o.value.get("k").exists(_.str == "name") && bound.contains(o("v").str) =>
      ujson.Obj("k" -> "name", "v" -> compName(o("v").str))
    case o: ujson.Obj if o.value.get("k").exists(_.str == "assign") && bound.contains(o("x").str) =>
      ujson.Obj("k" -> "assign", "x" -> compName(o("x").str), "e" -> renameBound(o("e"), bound))
    case o: ujson.Obj => ujson.Obj.from(o.value.map { case (k, x) => k -> renameBound(x, bound) }.toSeq)
    case a: ujson.Arr => ujson.Arr.from(a.value.map(renameBound(_, bound)))
    case other        => other
  }

  /** Python 3 gives a comprehension its own scope: `x = 1; [x for x in xs]; x` is still
    * `1`. Core's `forIn` binds into the enclosing environment, so left alone the loop
    * variable would LEAK -- a later read of an outer `x` would see the last element, a
    * silent wrong answer. Every `forIn` the lowering produced is therefore rebound to
    * `compName` and its body renamed to match; names bound in the body from the loop
    * variable (the frontend's destructuring `k = $comp$x[0]`) follow it. The first
    * loop's iterable is left alone: Python evaluates it in the enclosing scope. Nested
    * generators share one scope in Python too, so a rebound inner `x` mapping to the same
    * synthetic name is the faithful reading, not a collision. */
  def renameCompBinders(v: ujson.Value): ujson.Value = v match {
    case o: ujson.Obj if o.value.get("k").exists(_.str == "forIn") =>
      val x = o("x").str
      var bound = Set(x)
      seqStmts(o("body")).foreach { st =>
        if (st.value.get("k").exists(_.str == "assign") &&
            (jsonNames(st("e")) intersect bound).nonEmpty) bound += st("x").str
      }
      ujson.Obj("k" -> "forIn", "x" -> compName(x), "e" -> o("e"),
                "body" -> renameBound(renameCompBinders(o("body")), bound))
    case o: ujson.Obj => ujson.Obj.from(o.value.map { case (k, x) => k -> renameCompBinders(x) }.toSeq)
    case a: ujson.Arr => ujson.Arr.from(a.value.map(renameCompBinders))
    case other        => other
  }

  /** Lower a comprehension block to a prelude and a value: the container temporary is
    * a fresh boxed list (or dict), the loop fills it through the `append`/indexed-store
    * calls the frontend already spelled out, and the value is a read of the temporary.
    * Under `.python` a list literal allocates, so `tmp0.append(e)` writes through the
    * payload and `tmp0` afterwards IS the comprehension.
    *
    * Generator expressions retain a separate suspension node. The renderer's frame
    * compiler evaluates the first iterable at creation and suspends the body; consumer
    * names do not justify replacing a lazy expression with an eager list. A set
    * comprehension stays `expr:setComp`: Core has no set value. */
  def comprehensionLowering(b: Block): Option[(List[ujson.Obj], ujson.Obj)] =
    comprehensionParts(b).map { case (tmp, kind, loop) =>
      kind match {
        case "set"                 => (Nil, hole("expr:setComp"))
        case "gen" =>
          pythonSourceInfo(b, "genexpressions").filter(_ != ujson.Null) match {
            case None => (Nil, hole("genexpr:source-metadata"))
            case Some(metadata) =>
              val parts = seqStmts(renameCompBinders(stmt(loop)))
                .filterNot(_("k").str == "skip")
              if (parts.isEmpty || parts.last("k").str != "forIn")
                (Nil, hole("genexpr:outer-loop-shape"))
              else {
                val value = ujson.Obj("k" -> "genExpr", "sink" -> localName(tmp),
                  "body" -> parts.last, "generator" -> metadata)
                val result = freshExprVTemp()
                // Only preparation of the first iterable runs outside the frame.
                (parts.init :+ ujson.Obj("k" -> "assign", "x" -> result, "e" -> value),
                 ujson.Obj("k" -> "name", "v" -> result))
              }
          }
        case _ =>
          val init =
            if (kind == "dict") ujson.Obj("k" -> "dictE", "pairs" -> ujson.Arr())
            else ujson.Obj("k" -> "listE", "items" -> ujson.Arr())
          renameCompBinders(stmt(loop)) match {
            case fill: ujson.Obj =>
              (List(ujson.Obj("k" -> "assign", "x" -> localName(tmp), "e" -> init), fill),
               ujson.Obj("k" -> "name", "v" -> localName(tmp)))
            case _ => (Nil, hole("expr:comprehension-shape"))
          }
      }
    }

  /** Python's frontend turns statement-expressions (comprehensions, display literals)
    * into a BLOCK whose last child is the value. Split it into prelude statements and
    * the value expression rather than losing it to a hole. */
  def valueOf(n: AstNode): (List[ujson.Obj], ujson.Obj) = n match {
    case x if ktReceiverTemp.nonEmpty && ktReceiverTemp.contains(x.id()) => (Nil, ktReceiverTemp(x.id()))
    case b: Block if jsLiteral(b).exists(holeFreeJson) => (Nil, jsLiteral(b).get)
    case b: Block =>
      val all = kidsOf(b)
      // C++ stack construction reaches here whenever the constructed object is the value
      // of an assignment, an argument or a `return`, which is most of the time. Splitting
      // it into "two statements and an identifier" is what made `Expr.alloc` unreachable:
      // the pieces are individually meaningless and the middle one is the constructor.
      ctorAlloc(all) match {
        case Some(a) => (Nil, a)
        case None =>
          // A comprehension in a STORED position: `ys = [..]`, `return [..]`. The loop
          // variable must not leak here either, so this goes through the same lowering.
          comprehensionLowering(b).getOrElse(all match {
            case Nil  => (Nil, hole("expr:empty-block"))
            case ks   => (stmts(ks.init), expr(ks.last))
          })
      }
    // `006-reduce-remaining-holes`: an assignment/increment nested anywhere inside
    // this position's own value now threads its prelude out too (research.md §3) --
    // `exprV`'s base case is `(Nil, expr(other))`, identical to before, whenever
    // `other` contains no such construct.
    case other => exprV(other)
  }

  /** `for x in e:` — the Python frontend desugars it before we ever see it, into
    *     tmp = e.__iter__()
    *     while <UNKNOWN iteratorNonEmptyOrException>: { x = tmp.__next__(); body }
    * Recovering the `forIn` from that shape is what makes iteration translatable at all;
    * there is no FOR control structure in a Python CPG. */
  def forPattern(kids: List[AstNode]): Option[ujson.Obj] = kids match {
    case (a: Call) :: (w: ControlStructure) :: Nil
        if callName(a) == "<operator>.assignment" &&
           (w.controlStructureType == "WHILE" || w.controlStructureType == "DO") =>
      val ak = kidsOf(a)
      val wk = kidsOf(w)
      val iterVar = ak.headOption.collect { case i: Identifier => i.name }
      val condIsIter = wk.headOption.exists { c =>
        c.isInstanceOf[Unknown] && c.code.contains("iteratorNonEmptyOrException")
      }
      // rhs is `X.__iter__()`, possibly wrapped in a block that computes X first.
      def iterSource(rhs: AstNode): Option[(List[ujson.Obj], ujson.Obj)] = rhs match {
        case b: Block =>
          kidsOf(b) match {
            case Nil => None
            case ks  => iterSource(ks.last).map { case (prelude, e) => (ks.init.map(stmt) ++ prelude, e) }
          }
        case c: Call if c.name == "__iter__" =>
          // the iterable's own prelude (an impure block, a walrus) runs once, before the loop
          kidsOf(c).find(aidx(_) == -1).flatMap(asField).map { case (r, _) => exprV(r) }
        case _ => None
      }
      for {
        tmp  <- iterVar
        if condIsIter && ak.size == 2 && wk.size >= 2
        src  <- iterSource(ak(1))
        body <- wk.lift(1).collect { case b: Block => b }
        bk    = kidsOf(body)
        first<- bk.headOption
        (x, ok) = first match {
          case nx: Call if callName(nx) == "<operator>.assignment" =>
            kidsOf(nx) match {
              case (i: Identifier) :: (nc: Call) :: Nil if nc.name == "__next__" =>
                val recvOk = kidsOf(nc).find(aidx(_) == -1).flatMap(asField)
                  .exists { case (r, _) => r.isInstanceOf[Identifier] &&
                                           r.asInstanceOf[Identifier].name == tmp }
                (i.name, recvOk)
              case _ => ("", false)
            }
          case _ => ("", false)
        }
        if ok
        (prelude, iterable) = rangeHeader(src._1, src._2)
      } yield seqOf(prelude :+ ujson.Obj(
        "k" -> "forIn", "x" -> x, "e" -> iterable, "body" -> seqOf(bk.tail.map(stmt))))
    case _ => None
  }

  /** `for x in range(...)`: the frontend evaluates the iterable into a temporary
    * (`tmp = range(n)`) that only the loop reads, so the `range` object itself is never
    * observable -- only the integers it yields, in order. That sequence is exactly what
    * the reserved builtin `<python-range>` (`Stdlib.rangeBuiltin`) computes, so the
    * header is rewritten to it. Anywhere else `range(...)` stays the `call:range` hole:
    * a range is a lazy immutable sequence (`range(3) == [0, 1, 2]` is False), not a list.
    * Only the builtin name is rewritten: a module function named `range` is called under
    * its qualified name and never reaches this shape. */
  def rangeHeader(prelude: List[ujson.Obj], e: ujson.Obj): (List[ujson.Obj], ujson.Obj) =
    (prelude.lastOption, e.value.get("k").map(_.str), e.value.get("v")) match {
      case (Some(a), Some("name"), Some(tmp))
          if a.value.get("k").exists(_.str == "assign") && a.value.get("x").contains(tmp) &&
             a("e").objOpt.exists(c => c.get("k").exists(_.str == "call") &&
               c.get("f").exists(_.str == "range") &&
               c.get("args").exists(_.arr.forall(_.objOpt.exists(_.get("k").exists(k =>
                 !Set("kwargE", "starred", "dstarred").contains(k.str)))))) =>
        (prelude.init, ujson.Obj("k" -> "call", "f" -> "<python-range>", "args" -> a("e")("args")))
      case _ => (prelude, e)
    }

  /** Run `f` with `gotoAsBreak` cleared, and restore it afterwards.
    *
    * Used when descending into a loop body. `singleLabelOk`'s own `while(true){...;
    * brk}` encoding is genuinely UNSOUND for a `goto` inside a loop -- `Stmt.brk`
    * only exits the INNERMOST loop it is lexically inside, so a `goto` nested one
    * level deeper than the synthetic wrapper would only escape that inner loop,
    * landing in the wrong place -- so `gotoAsBreak` must never fire once execution
    * has descended into a real loop, and `methodBody`'s own `singleLabelOk` check
    * (`!insideLoop(g)`) already guarantees no goto using this mechanism sits inside
    * one; this clears it anyway, so that if that proof is ever weakened, the
    * failure is a `control:GOTO` hole rather than a `break` that silently leaves
    * the wrong loop.
    *
    * `009-reduce-remaining-holes-4`, loop-nesting generalization: `gotoTailStmts`
    * is deliberately NOT cleared here anymore (it was, originally, for the
    * identical defense-in-depth reason `gotoAsBreak` still is). `multiLabelOk`'s
    * own mechanism -- splicing a copy of a label's tail in place of the `goto`,
    * guaranteed (by `tailAlwaysExits`) to bottom out in an unconditional `return`
    * -- is SOUND regardless of how many loops/switches the `goto` is nested
    * inside (`Stmt.ret` propagates through `.loop`/`.forIn`/`.breakBlock`
    * unchanged; only `.brk` gets caught -- confirmed directly against
    * `Semantics.lean`'s own `execStmt`). Clearing it here would have silently
    * reintroduced the exact `control:GOTO` hole this whole generalization exists
    * to remove, for every goto nested inside a loop -- found live, this session,
    * the moment a loop-nested-goto fixture kept holing despite `multiLabelOk`
    * itself evaluating `true`. */
  def outsideLoopScope[A](f: => A): A = {
    val savedBreak = gotoAsBreak
    gotoAsBreak    = None
    val r = f
    gotoAsBreak   = savedBreak
    r
  }

  /** Rewrite every `continue` that belongs to *this* loop into `step; continue`.
    *
    * This is the whole of the `for`/`while` difference, and it is why the textbook
    * desugaring is not enough. `for (i = 0; i < n; i++) { if (p) continue; f(i); }`
    * becomes `i = 0; while (i < n) { ...; i++ }`, and a `continue` in the body jumps
    * straight back to the test **without running `i++`** — an infinite loop, from a
    * translation that type-checks and looks right. C's `continue` in a `for` jumps to the
    * *step*, so putting a copy of the step in front of each `continue` is not an
    * approximation: it is exactly what the standard says, and it is why this does not
    * need a hole.
    *
    * The recursion stops at `loop` and `forIn`, because a `continue` inside a nested loop
    * belongs to *that* loop and must not be given this one's step. `break` is left alone:
    * C's `break` leaves the loop without running the step, which is what the desugared
    * `break` already does.
    *
    * Duplicating the step is safe however many times it appears — each copy runs on a
    * path where the original would have run exactly once. */
  def pushStep(v: ujson.Value, step: ujson.Value): ujson.Value = v match {
    case o: ujson.Obj =>
      o.value.get("k").map(_.str) match {
        case Some("cont") =>
          ujson.Obj("k" -> "seq", "a" -> step, "b" -> ujson.Obj("k" -> "cont"))
        case Some("loop") | Some("forIn") => o
        case _ =>
          ujson.Obj.from(o.value.toList.map { case (k, x) => (k, pushStep(x, step)) })
      }
    case a: ujson.Arr => ujson.Arr.from(a.value.toList.map(x => pushStep(x, step)))
    case other        => other
  }

  /** A C-family `for (init; cond; step) body`.
    *
    *     init; while (cond) { body-with-step-before-each-continue; step }
    *
    * Joern gives the four clauses as the FOR node's children in source order, with `body`
    * last, and **omits** any clause the source left out — so a node with fewer than four
    * children is ambiguous (is the single expression the condition or the step?) and there
    * is nothing in the graph that says which. Those keep a hole that names the ambiguity
    * rather than picking. Measured on `crypto/`: 194 of 205 `for`s carry all four.
    *
    * `LOCAL` children (`for (int i = 0; ...)`) are declarations and carry no behaviour;
    * the initializing assignment is a separate child and is kept. */
  /** Rewrite every `continue` belonging to *this* do-while into `if (C) continue else
    * break`. See the `DO` case for why: a do-while's `continue` jumps to the condition
    * test, and the `while (true)` shape has no test to jump to. Stops at nested
    * `loop`/`forIn` for the same reason `pushStep` does. */
  /** A bounded label for an unmapped operator.
    *
    * `mfn.stripPrefix("<operator>.")` assumes the name HAS that prefix. Joern also emits
    * bare `<operator>()`, which left the prefix in place and produced
    * `op:<operator>():bool()` -- frontend text verbatim, so the label space grew with the
    * corpus and the ledger's group-by-cause counted one "cause" per spelling. Anything
    * that is not a clean `<operator>.name` becomes `op:unnamed-operator`. */
  def opLabel(mfn: String): String = {
    val n = canonicalOperatorName(mfn).stripPrefix("<operator>.")
    if (n.isEmpty || n.contains("<") || n.contains("(")) "unnamed-operator" else n
  }

  def pushDoTest(v: ujson.Value, cond: ujson.Value, prelude: List[ujson.Obj] = Nil): ujson.Value = v match {
    case o: ujson.Obj =>
      o.value.get("k").map(_.str) match {
        case Some("cont") =>
          seqOf(prelude :+ ujson.Obj("k" -> "ifte", "c" -> cond, "t" -> ujson.Obj("k" -> "cont"),
                    "e" -> ujson.Obj("k" -> "brk")))
        case Some("loop") | Some("forIn") => o
        case _ =>
          ujson.Obj.from(o.value.toList.map { case (k, x) => (k, pushDoTest(x, cond, prelude)) })
      }
    case a: ujson.Arr => ujson.Arr.from(a.value.toList.map(x => pushDoTest(x, cond, prelude)))
    case other        => other
  }

  // The test's effects run on every check, including the final false check.
  // A continue in the body returns to these effects; a break bypasses them.
  def conditionedLoop(prelude: List[ujson.Obj], cond: ujson.Obj, body: ujson.Value): ujson.Obj =
    if (prelude.isEmpty) ujson.Obj("k" -> "loop", "c" -> cond, "body" -> body)
    else ujson.Obj("k" -> "loop", "c" -> ujson.Obj("k" -> "bool", "v" -> true),
      "body" -> seqOf(prelude :+ ujson.Obj("k" -> "ifte", "c" -> cond,
        "t" -> body, "e" -> ujson.Obj("k" -> "brk"))))

  /** The kept clauses of a C `for`, keyed by their ORDER (1 init, 2 cond, 3 step, 4 body),
    * or None unless every order is distinct, within 1..4, and the body is present. */
  def forClausesByOrder(ks: List[AstNode]): Option[Map[Int, AstNode]] = {
    val m = ks.map(k => k.order -> k).toMap
    if (m.size == ks.size && m.keySet.subsetOf(Set(1, 2, 3, 4)) && m.contains(4)) Some(m) else None
  }

  def forStmt(cs: ControlStructure): ujson.Obj = {
    val ks = kidsOf(cs).filterNot(_.isInstanceOf[Local])
    // Go spec, "For statements": "A "for" statement specifies repeated execution of a
    // block. There are three forms: The iteration may be controlled by a single
    // condition, a "for" clause, or a "range" clause." The four-child shape below is the
    // "for" clause (init; cond; post; body), shared with C/Java/JS. The other two Go
    // forms:
    //   * `for cond { body }` -- two children, the first a `bool`-typed expression: the
    //     condition is "simply an expression" and the loop is `while`. Gated on the
    //     static type BECAUSE a `range` loop can also arrive with two children (its
    //     clause and its body), and a range clause is not a boolean: misreading it as a
    //     condition would be the silent-wrong-answer this exporter exists to refuse.
    //   * `for { body }` -- one child: "If the condition is absent, it is equivalent to
    //     the boolean value true."
    //   * `range` stays a hole with its own name. Its iteration ORDER over a map "is not
    //     specified and is not guaranteed to be the same from one iteration to the next"
    //     (same section), so even once the clause's shape is known, a program that
    //     observes that order is out of contract; over a slice the order is index order.
    if (goFile && ks.size == 2 && !ks(0).isInstanceOf[Block] && staticTypeOf(ks(0)) == "bool")
      outsideLoopScope {
        val (condPrelude, cond) = exprV(ks(0))
        conditionedLoop(condPrelude, cond, stmt(ks(1)))
      }
    else if (goFile && ks.size == 1)
      outsideLoopScope {
        ujson.Obj("k" -> "loop", "c" -> ujson.Obj("k" -> "bool", "v" -> true), "body" -> stmt(ks(0)))
      }
    else if (goFile && ks.size != 4) holeS("control:FOR:range")
    // C `for (init; cond; step) body` with clauses left out (`for (;;)`, `for (i = 0;; i++)`):
    // c2cpg omits a missing condition/step but numbers the children it keeps by clause --
    // ORDER 1 init, 2 condition, 3 step, 4 body (checked live on all six combinations) --
    // so each clause is identified by its order, never by its position in the list. A
    // missing condition is `true` (C 6.8.5.3p2), a missing init or step does nothing.
    // Any other shape (a repeated or unknown order) keeps the hole.
    else if (ks.size != 4 && c2cpgFile && forClausesByOrder(ks).isDefined) outsideLoopScope {
      val byOrder = forClausesByOrder(ks).get
      val (condPrelude, cond) = byOrder.get(2).map(exprV).getOrElse((Nil, ujson.Obj("k" -> "bool", "v" -> true)))
      val step = byOrder.get(3).map(stmt).getOrElse(skip)
      val body = pushStep(stmt(byOrder(4)), step)
      seqOf(List(byOrder.get(1).map(stmt).getOrElse(skip),
                 conditionedLoop(condPrelude, cond,
                   ujson.Obj("k" -> "seq", "a" -> body, "b" -> step))))
    }
    else if (cFile && ks.size >= 2 && ks.size < 4) cForElided(cs, ks)
    else if (ks.size != 4) holeS("control:FOR:elided-clause")
    else outsideLoopScope {
      val (condPrelude, cond) = exprV(ks(1))
      val step = stmt(ks(2))
      val body = pushStep(stmt(ks(3)), step)
      seqOf(List(stmt(ks(0)),
                 conditionedLoop(condPrelude, cond,
                   ujson.Obj("k" -> "seq", "a" -> body, "b" -> step))))
    }
  }

  /** C `for` with an elided clause (C11 6.8.5.3): "Both clause-1 and expression-3 can be
    * omitted. An omitted expression-2 is replaced by a nonzero constant." -- so `for (;;)`
    * is an infinite loop left only by `break`/`return`, exactly Go's `for { }`.
    *
    * c2cpg keeps the clause SLOT in each child's `order`: clause-1 is always present (an
    * empty `BLOCK` when elided, after any `LOCAL`s it declares), then expression-2 at +1,
    * expression-3 at +2 and the body at +3, with an elided expression simply absent.
    * Measured on Joern 4.0.606 for every elision pattern (`for(;;)`, `for(i=0;;i++)`,
    * `for(;i<n;)`, `for(i=0;i<n;)`, `for(;;i++)`, `for(i=0;;)`, declarations in clause-1,
    * comma clauses). An elided clause-1 is an empty `BLOCK` and lowers to `skip`. The
    * slots are read from the raw children; anything that does not fit
    * exactly that layout (a slot outside 0..3, a repeated slot, no clause-1, or the body
    * not last) keeps the `control:FOR:elided-clause` hole. */
  def cForElided(cs: ControlStructure, ks: List[AstNode]): ujson.Obj = {
    val raw = cs.astChildren.collect { case a: AstNode => a }.l.filterNot(_.isInstanceOf[Local])
    val ok0 = raw.size == ks.size && raw.nonEmpty
    val base = if (ok0) raw.head.order else 0
    val slots = if (ok0) raw.map(_.order - base) else Nil
    val layoutOk = ok0 && slots.distinct.size == slots.size && slots.forall(s => s >= 0 && s <= 3) &&
      slots.head == 0 && slots.last == 3 && slots == slots.sorted
    if (!layoutOk) holeS("control:FOR:elided-clause")
    else outsideLoopScope {
      val bySlot: Map[Int, AstNode] = slots.zip(ks).toMap
      val (condPrelude, cond) = bySlot.get(1).map(exprV)
        .getOrElse((Nil, ujson.Obj("k" -> "bool", "v" -> true)))
      val step = bySlot.get(2).map(stmt).getOrElse(skip)
      val body = pushStep(stmt(bySlot(3)), step)
      // An elided clause-1 is an empty `BLOCK` with no children: nothing to evaluate.
      val init = bySlot(0) match {
        case b: Block if kidsOf(b).isEmpty => skip
        case n                            => stmt(n)
      }
      seqOf(List(init,
                 conditionedLoop(condPrelude, cond,
                   ujson.Obj("k" -> "seq", "a" -> body, "b" -> step))))
    }
  }

  /** Assignment, including the augmented forms, to any of the three target shapes. */
  /** `009-reduce-remaining-holes-4`: given the RHS of what MIGHT be a local cursor
    * variable's single defining assignment, the `(base, offset)` pair to seed it
    * with -- `p`'s own string binding, and `p$off`'s starting value -- or `None` if
    * this RHS shape isn't one this mechanism can safely seed. Three shapes: `q ± n`/
    * `n + q` (`q` an ALREADY-tracked cursor: `p` aliases `q`'s own original string,
    * `p$off` starts at `q`'s CURRENT offset shifted by `n` -- a SNAPSHOT taken now,
    * not an ongoing reference, since `p$off` is a fresh, independent Core local from
    * this point on, exactly like every other plain local); or a plain (non-cursor)
    * identifier/field access (`p` starts at position `0` of whatever ordinary value
    * that expression currently holds -- `expr`'s own ordinary translation already
    * handles either shape correctly as a value; C's own type system has already
    * verified it is char*-compatible, since this is a plain `=` into a
    * `char*`-declared local). Sees through any number of wrapping `<operator>.cast`
    * layers first (`p = (char*)zStr;`), the same idiom
    * `stripCastsForPointerCall`/`isNullLiteral` already see through elsewhere here.
    *
    * Deliberately excludes a BARE cursor identifier as RHS (`p = q;`, `q` already
    * tracked, no arithmetic) -- not for a semantic reason (the `n = 0` case of the
    * arithmetic shapes above would be the obvious answer) but a soundness one:
    * `strCursorEligible` has no bucket accounting for "`q` appears as the bare RHS
    * of some OTHER identifier's assignment" for `q` ITSELF, so admitting that shape
    * here without ALSO adding and correctly gating that bucket would let `q` stay
    * eligible while `p`'s OWN eligibility might independently fail for an unrelated
    * reason, in which case `p` would fall through to the ordinary (non-cursor)
    * case below -- `expr(q)`, `q`'s ORIGINAL, offset-0 string -- silently wrong if
    * `q` had already advanced. Out of scope for the same reason local-to-local
    * chains are (see the population call site below): correctly making it safe
    * needs a fixed-point over eligibility this first version does not do. Missing
    * this shape only means fewer locals qualify, never a wrong translation of one
    * that does.
    *
    * Used identically at TWO sites that must never disagree: the population filter
    * below (as a plain `.isDefined` guard -- ONLY a local whose one defining
    * assignment has a seedable RHS may ever enter `strCursorParams` at all) and
    * `assignTo`'s own matching case (which calls `.get` on the exact same input,
    * guaranteed non-empty by that population-time guard already having run). */
  def cursorBaseAndOffset(n: AstNode): Option[(ujson.Obj, ujson.Obj)] = n match {
    case cst: Call if callName(cst) == "<operator>.cast" && kidsOf(cst).size == 2 =>
      cursorBaseAndOffset(kidsOf(cst)(1))
    // `010-reach-90pct-hole-free`: `pResult = p = sqlite3_malloc64(...);` -- a C
    // chained assignment, which Joern parses as `pResult = (p = sqlite3_malloc64(...))`,
    // a NESTED `<operator>.assignment` Call as `pResult`'s own RHS -- previously
    // matched NO case here at all (an assignment node is not a cast, not `&q[n]`,
    // not `q +/- n`, not a bare name, not a field access, and its
    // `<operator>.assignment` methodFullName fails the call-seed case's own
    // `!startsWith("<operator>")` guard), so `pResult`'s own candidacy silently
    // failed regardless of what the chain's ULTIMATE value actually was.
    // `pResult`'s value is exactly whatever this nested assignment's OWN RHS value
    // is -- recursing into it is the same "see through one layer" reasoning the
    // cast case just above already uses, just for a different wrapper shape.
    // Confirmed live: `sqlite3_create_filename`'s own `pResult = p =
    // sqlite3_malloc64(nByte);`, `charFunc`'s `zOut = z = sqlite3_malloc64(...);`
    // -- both real, common SQLite idioms, and in both, the OUTER name (`pResult`/
    // `zOut`) is exactly as safe a cursor as any other call-seeded local; nothing
    // about `isChainedAssignRhs` (`strCursorEligible`'s own guard, unchanged by
    // this) is affected -- that guard's own INNER-name exclusion is a property of
    // the INNER name's occurrences elsewhere in the function, orthogonal to
    // whether the OUTER name can resolve a base at all. */
    case asn: Call if callName(asn) == "<operator>.assignment" && kidsOf(asn).size == 2 =>
      cursorBaseAndOffset(kidsOf(asn)(1))
    // `010-reach-90pct-hole-free`: `&q[n]`, `q` an ALREADY-tracked cursor --
    // identical in meaning to `q + n` (C's own `&q[n]` IS `q + n`), just
    // spelled with `&`+index instead of `+`, exactly the same equivalence
    // `cursorAddrOf` (the ADDRESS-OF EXPRESSION dispatch, `callExpr`'s own
    // `<operator>.addressOf` case) already trusts for a cursor's OWN
    // address-of sites -- this is that SAME equivalence, reached from the
    // LOCAL cursor-SEEDING side instead (`pEnd = &pIter[8];`). Confirmed
    // live to matter: SQLite's own `pEnd = &pIter[8];`/`pEnd = &pCell[n];`
    // idiom (`btreeParseCellPtr` and siblings) left `pEnd` unseedable, so
    // its later `pIter < pEnd` comparison could never use the same-base
    // mechanism even once `pIter` itself became a tracked cursor.
    case addr: Call if callName(addr) == "<operator>.addressOf" =>
      kidsOf(addr) match {
        case List(idx) =>
          asIndex(idx).flatMap { case (recv, i) =>
            rawLocalOrParamName(recv).map(localName).filter(strCursorParams.contains).map { nm =>
              (ujson.Obj("k" -> "name", "v" -> nm),
               ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                         "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")), "b" -> expr(i)))
            }
          }
        case _ => None
      }
    case c: Call if (callName(c) == "<operator>.addition" || callName(c) == "<operator>.subtraction") &&
                     kidsOf(c).size == 2 &&
                     rawLocalOrParamName(kidsOf(c)(0)).map(localName).exists(strCursorParams.contains) &&
                     !isCString(kidsOf(c)(1)) =>
      val nm = rawLocalOrParamName(kidsOf(c)(0)).map(localName).get
      val op = if (callName(c) == "<operator>.addition") "+" else "-"
      Some((ujson.Obj("k" -> "name", "v" -> nm),
            ujson.Obj("k" -> "binop", "op" -> offsetOp(op),
                      "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")), "b" -> expr(kidsOf(c)(1)))))
    case c: Call if callName(c) == "<operator>.addition" && kidsOf(c).size == 2 &&
                     rawLocalOrParamName(kidsOf(c)(1)).map(localName).exists(strCursorParams.contains) &&
                     !isCString(kidsOf(c)(0)) =>
      val nm = rawLocalOrParamName(kidsOf(c)(1)).map(localName).get
      Some((ujson.Obj("k" -> "name", "v" -> nm),
            ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                      "a" -> ujson.Obj("k" -> "name", "v" -> (nm + "$off")), "b" -> expr(kidsOf(c)(0)))))
    // `010-reach-90pct-hole-free` US4: `end = z + n;`, `z` a PLAIN (non-cursor)
    // identifier -- confirmed live to matter (`scan_len`-style fixtures: `z`
    // itself is never independently dereferenced/compared, only used to SEED
    // `p`/`end`, so `z` never qualifies as its own tracked cursor, and the two
    // arithmetic cases above -- which both require the identifier operand to
    // ALREADY be `strCursorParams`-tracked -- never fire). The fresh base's
    // own starting offset is simply the arithmetic amount itself (there is no
    // prior `$off` to add to, unlike the two cases above): `0 + n` / `0 - n`.
    // Symmetric with the bare-identifier case just below (same "not itself a
    // tracked cursor" guard), just for the `ident +/- int` SHAPE rather than a
    // bare identifier alone.
    case c: Call if (callName(c) == "<operator>.addition" || callName(c) == "<operator>.subtraction") &&
                     kidsOf(c).size == 2 &&
                     rawLocalOrParamName(kidsOf(c)(0)).map(localName).exists(nm => !strCursorParams.contains(nm)) &&
                     !isCString(kidsOf(c)(1)) =>
      val nm = rawLocalOrParamName(kidsOf(c)(0)).map(localName).get
      val op = if (callName(c) == "<operator>.addition") "+" else "-"
      Some((ujson.Obj("k" -> "name", "v" -> nm),
            ujson.Obj("k" -> "binop", "op" -> offsetOp(op),
                      "a" -> ujson.Obj("k" -> "int", "v" -> 0), "b" -> expr(kidsOf(c)(1)))))
    case c: Call if callName(c) == "<operator>.addition" && kidsOf(c).size == 2 &&
                     rawLocalOrParamName(kidsOf(c)(1)).map(localName).exists(nm => !strCursorParams.contains(nm)) &&
                     !isCString(kidsOf(c)(0)) =>
      val nm = rawLocalOrParamName(kidsOf(c)(1)).map(localName).get
      Some((ujson.Obj("k" -> "name", "v" -> nm),
            ujson.Obj("k" -> "binop", "op" -> offsetOp("+"),
                      "a" -> ujson.Obj("k" -> "int", "v" -> 0), "b" -> expr(kidsOf(c)(0)))))
    case _ if rawLocalOrParamName(n).exists(nm => !strCursorParams.contains(localName(nm))) =>
      Some((expr(n), ujson.Obj("k" -> "int", "v" -> 0)))
    // `010-reach-90pct-hole-free`: a BARE, ALREADY-tracked cursor as RHS
    // (`pIter = pCell;`, `pCell` itself a tracked cursor) -- previously
    // deliberately EXCLUDED here (this function's own doc comment above)
    // because `strCursorEligible` had no bucket accounting for "q appears as
    // the bare RHS of some OTHER identifier's assignment" for q ITSELF.
    // `assignRhsReads` (`strCursorEligible`'s own eligibility computation)
    // now accounts for exactly this occurrence, for ANY LHS shape -- closing
    // the specific gap this exclusion existed to work around. `pIter` starts
    // as a SNAPSHOT of `pCell`'s CURRENT value at `pCell`'s CURRENT offset --
    // identical in shape to the `q +/- n` case above with `n = 0`, and
    // populated into `strCursorBase` the same generic way (this function's
    // own "name" return shape), so `pIter`/`pCell` compare as the same base.
    // Confirmed live to matter: SQLite's own `pIter = pCell;` idiom
    // (`btreeParseCellPtr` and its many siblings), where `pCell` is a
    // pointer PARAMETER and `pIter` walks forward from it.
    case _ if rawLocalOrParamName(n).exists(nm => strCursorParams.contains(localName(nm))) =>
      val nm = rawLocalOrParamName(n).map(localName).get
      Some((ujson.Obj("k" -> "name", "v" -> nm), ujson.Obj("k" -> "name", "v" -> (nm + "$off"))))
    case fa if asField(fa).isDefined =>
      Some((expr(fa), ujson.Obj("k" -> "int", "v" -> 0)))
    // `010-reach-90pct-hole-free` US4: a call RHS (`zSql = sqlite3_value_text(...)`)
    // -- previously tried here and reverted after a real regression (two
    // functions gained a new hole, traced to the eligibility filter using
    // `.find` instead of requiring exactly one defining assignment -- see
    // that filter's own doc comment, near `strCursorParams = ... m.local.l
    // ...`, for the fixed version and the exact `sqlite3PagerOpen`/
    // `zPathname` counterexample that caught it). Reintroduced now that the
    // filter independently guarantees `l`'s ONE bare assignment is exactly
    // this RHS (not a coincidentally-first-found one) AND that no index/
    // field write through `l`'s name exists anywhere in the method -- both
    // preconditions this call-seed case itself needs but cannot check on
    // its own (it only ever sees the one RHS it was handed). The same
    // "offset 0 of whatever ordinary value this expression holds" trust as
    // the bare-identifier/field-access cases just above, generalized to a
    // call's return value: nothing about the reasoning is specific to an
    // identifier or field access, and `expr()`'s own ordinary translation
    // already handles a call's value correctly (or dynamically holes on an
    // unresolved callee, exactly as it would with or without this case).
    //
    // Restricted to a GENUINE named call (`!startsWith("<operator>")`) --
    // a real, live-caught bug in this case's first version: Joern represents
    // an array-LITERAL initializer (`char buf[] = {0, 'a', ...};`) as a Call
    // node too (`<operator>.arrayInitializer`), which an unrestricted
    // `case call: Call` matches just as readily as a genuine function call.
    // That wrongly treated a literal array's OWN declaration as a fresh
    // "offset 0" cursor seed, corrupting an unrelated, already-correct
    // translation (`zUtf16ErrMsg` in a real corpus function) into cursor
    // arithmetic over a value that was never a string in the first place --
    // confirmed live via a full corpus re-export before this restriction
    // was added, not a hypothetical.
    case call: Call if !callName(call).startsWith("<operator>") =>
      Some((expr(call), ujson.Obj("k" -> "int", "v" -> 0)))
    case _ => None
  }

  /** Bind a NAME: a local `assign`, or -- at module scope, or for a name a `global`
    * statement rebound -- a write to the globals frame. For a Python module the write also
    * lands in the module OBJECT: Language Reference §3.2.9 (Modules) defines a module's
    * namespace as a dictionary in which "attribute assignment updates the module's
    * namespace dictionary, e.g. `m.x = 1` is equivalent to `m.__dict__["x"] = 1`", and
    * §5.4.1 (Loaders) has the module body execute in that same dictionary -- so every
    * module-level binding IS a module attribute, written when the body's statement runs,
    * with the value the body computed. Python reads and writes use the same module
    * object, so an attribute write and a function's global read cannot drift apart.
    * The shared globals frame holds reserved module references and interpreter
    * metadata. (`<global>` C file scopes have no module object.) */
  def bindingRead(nm: String): ujson.Obj =
    if (pyFile && isGlobalWrite(nm)) pythonModuleRead(mangleName(nm, currentClass))
    else ujson.Obj("k" -> "name", "v" -> nm)

  def bindName(nm: String, e: ujson.Value): ujson.Obj =
    if (!isGlobalWrite(nm)) ujson.Obj("k" -> "assign", "x" -> nm, "e" -> e)
    else if (pyModuleFullNames.contains(currentModuleFull))
      ujson.Obj("k" -> "setField", "r" -> moduleRef(currentModuleFull),
                "f" -> mangleName(nm, currentClass), "v" -> e)
    else ujson.Obj("k" -> "setGlobal", "x" -> nm, "e" -> e)

  def assignTo(lhs: AstNode, rhs: AstNode, aug: Option[String]): ujson.Obj = {
    val (prelude, rhsValue) = valueOf(rhs)
    val targetBeforeRhs = Set("java", "js").contains(numericFamily) || (pyFile && aug.isDefined)
    var targetPrelude = List.empty[ujson.Obj]
    def beforeRhs(e: ujson.Obj): ujson.Obj = {
      if (!targetBeforeRhs || prelude.isEmpty) e
      else {
        val tmp = freshExprVTemp()
        targetPrelude = targetPrelude :+ ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> e)
        ujson.Obj("k" -> "name", "v" -> tmp)
      }
    }
    // An ordinary store converts to the destination type before later reads
    // observe it, including stores through a field/index/reference. Compound
    // assignments first compute with the promoted operands and narrow the final
    // result in combine; narrowing their RHS early changes division and shifts.
    val rhsE = if (aug.isEmpty) narrowAssignment(lhs, rhsValue) else rhsValue
    // `009-reduce-remaining-holes-4`: a PLAIN (non-augmented) `asIndex` target whose
    // index (or receiver) itself carries a value-producing side effect -- `arr[i++]
    // = v`, SQLite's own extremely common "append and advance" idiom (`z[iOut++] =
    // c`, `p->zBuf[p->nUsed++] = c`, `db->aVTrans[db->nVTrans++] = pVTab`) -- needs
    // populating BEFORE the `asIndex` case below runs, since a plain assignment has
    // no double-evaluation risk to guard against (unlike the augmented form: see
    // that case's own `pureNode` gate, kept unchanged) and so is free to thread a
    // prelude the same way `valueOf(rhs)` above already does for the RHS. Declared
    // here, not inline in the `case` below, because `core`'s own `match` only
    // produces the FINAL statement, and this needs to reach the function's own
    // trailing `seqOf(prelude :+ core)`.
    var indexPrelude = List.empty[ujson.Obj]
    def combine(cur: => ujson.Obj): ujson.Obj = aug match {
      case None     => rhsE
      // A compound assignment reads its old value before evaluating the RHS.
      // Preserve that value across lifted RHS assignments such as a += (a = b).
      case Some(op) => narrowAssignment(lhs, typedBinop(op, lhs, rhs, beforeRhs(cur), rhsE))
    }
    // `010-reach-90pct-hole-free`: is `r` a nested `<operator>.assignment` Call
    // (a C chained assignment's inner half) whose OWN LHS name is a
    // `ptrIrefAllocNames` candidate -- see the matching `assignTo` case's own
    // doc comment for the full reasoning. Returns that inner name.
    def chainedAllocInnerName(r: AstNode): Option[String] = r match {
      case inner: Call if callName(inner) == "<operator>.assignment" =>
        kidsOf(inner) match {
          case List(innerLhs: Identifier, _) => Some(localName(innerLhs.name)).filter(ptrIrefAllocNames.contains)
          case _ => None
        }
      case _ => None
    }
    // `010-reach-90pct-hole-free`: `*(z++)`/`*(++z)` -- `z` a `ptrIrefNames` name
    // wrapped in a pre/post increment, the operand shape `rawLocalOrParamName`
    // alone cannot see through (it only recognizes a BARE identifier/parameter,
    // exactly the same gap `derefWriteTarget`, `strCursorEligible`'s own
    // increment-unwrapping, already had to solve for the READ-ONLY cursor
    // mechanism -- needed here for the WRITE-CAPABLE one instead). Returns the
    // target name, the arithmetic op (`incrOps`), and whether it is POST (use
    // then advance) or PRE (advance then use).
    def ptrIrefIncrWriteTarget(n: AstNode): Option[(String, String, Boolean)] = n match {
      case inc: Call if incrOps.contains(callName(inc)) =>
        kidsOf(inc) match {
          case List(id) =>
            rawLocalOrParamName(id).map(localName).filter(ptrIrefNames.contains).map { nm =>
              (nm, incrOps(callName(inc)), callName(inc).startsWith("<operator>.post"))
            }
          case _ => None
        }
      case _ => None
    }
    val core = lhs match {
      // `010-reach-90pct-hole-free`: `*(z++) = v;`/`*(++z) = v;` -- SQLite's own
      // dominant buffer-write idiom (`sqlite3VdbeMemTranslate`'s own `*z++ =
      // (u8)(c & 0xFF);`, confirmed live -- this push's real target, and the
      // reason the plain bare-identifier `ptrIrefNames` case just below never
      // fired for it at all). POST: write through `z`'s CURRENT binding first
      // (an ordinary `setDerefIref` using `z`'s own name), THEN advance it --
      // two sequential statements, no temp variable needed, since the first
      // statement's use of `z` naturally happens before the second rebinds it.
      // PRE is the mirror image: advance first, use the NEW value. `aug.isEmpty`
      // -- `*(z++) += v` has no evidence of occurring in the real corpus and is
      // not attempted; the generic catch-all below still holes it honestly if
      // it ever does, exactly as before this case existed.
      case c: Call if aug.isEmpty && callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 &&
                       ptrIrefIncrWriteTarget(kidsOf(c)(0)).isDefined =>
        val (nm, op, isPost) = ptrIrefIncrWriteTarget(kidsOf(c)(0)).get
        val pRef = ujson.Obj("k" -> "name", "v" -> nm)
        val writeStmt = ujson.Obj("k" -> "setDerefIref", "p" -> pRef, "v" -> rhsE)
        val advanceStmt = ujson.Obj("k" -> "assign", "x" -> nm,
          "e" -> ujson.Obj("k" -> "binop", "op" -> op, "a" -> pRef, "b" -> ujson.Obj("k" -> "int", "v" -> 1)))
        if (isPost) seqOf(List(writeStmt, advanceStmt)) else seqOf(List(advanceStmt, writeStmt))
      // `009-reduce-remaining-holes-4`: `z += n`/`z -= n`, `z` a tracked byte cursor
      // (`strCursorParams`) -- advances `z$off` by `n`, an ordinary integer local,
      // leaving `z`'s own binding untouched. Checked BEFORE the general `cstr:
      // pointer-arith` guard just below for the identical reason `incrStmt`'s own
      // `strCursorParams` case is: `isCString(lhs)` would otherwise hole this first.
      case i: Identifier if (aug.contains("+") || aug.contains("-")) &&
                             strCursorParams.contains(localName(i.name)) =>
        val offNm = localName(i.name) + "$off"
        ujson.Obj("k" -> "assign", "x" -> offNm,
                  "e" -> ujson.Obj("k" -> "binop", "op" -> offsetOp(aug.get),
                                   "a" -> ujson.Obj("k" -> "name", "v" -> offNm), "b" -> rhsE))
      // `s += n` on a `char*` advances a pointer; see `cStringUnsafe`. The augmented form
      // never reaches `callExpr`, so it is guarded here too.
      // Spec 011 W2: `p += n` / `p -= n` on a byte pointer in a plain local, parameter or
      // field: `p = ptrAdd(p, +-n, 1)`.
      case i: Identifier if aug.exists(Set("+", "-").contains) && bytePtrExpr(lhs) && !bytePtrExpr(rhs) &&
                            !isPointerType(bareType(staticTypeOf(rhs))) && !isBoxed(localName(i.name)) &&
                            !strCursorParams.contains(localName(i.name)) =>
        val nm = localName(i.name)
        val k = if (isGlobalWrite(nm)) "setGlobal" else "assign"
        ujson.Obj("k" -> k, "x" -> nm,
                  "e" -> ptrAddE(beforeRhs(nameE(nm)), if (aug.get == "-") negE(rhsE) else rhsE, 1))
      case fa if aug.exists(Set("+", "-").contains) && bytePtrExpr(lhs) && !bytePtrExpr(rhs) &&
                  !isPointerType(bareType(staticTypeOf(rhs))) && asField(fa).exists(x => reevaluable(x._1)) =>
        val (r, f) = asField(fa).get
        val re = beforeRhs(expr(r))
        ujson.Obj("k" -> "setField", "r" -> re, "f" -> f,
                  "v" -> ptrAddE(ujson.Obj("k" -> "field", "a" -> re, "f" -> f),
                                 if (aug.get == "-") negE(rhsE) else rhsE, 1))
      case _ if cLikeFile && aug.isDefined && (isCString(lhs) || isCString(rhs)) =>
        holeS("cstr:pointer-arith")
      // `003-box-address-taken-locals`: a plain write to a boxed local/parameter
      // writes the box's one field instead of rebinding the name -- see `expr`'s
      // matching read-side case just above, and `boxedLocals`.
      case i: Identifier if isBoxed(localName(i.name)) =>
        val nm = localName(i.name)
        ujson.Obj("k" -> "setField", "r" -> boxRef(nm), "f" -> "v", "v" -> combine(boxField(nm)))
      // `006-reduce-remaining-holes`, Story 5: the C frontend spells BOTH
      // `int a[4];` and `int a[4] = {0};` as a synthetic assignment to `a`
      // (RHS `<operator>.alloc`/`<operator>.arrayInitializer`) -- confirmed live,
      // this session, against exactly this shape. For a recognized boxed array/
      // struct this is now `skip`, not translated: the unconditional prologue
      // already allocated `a`'s box (every field `.unit`), so the ONLY thing this
      // statement could still contribute is the source initializer's actual
      // values, which this increment does not model (out of scope, matching
      // spec.md's own "no VLA/malloc-sized allocation" exclusion in spirit --
      // every quickstart.md Story 5 acceptance scenario only reads a
      // previously-WRITTEN element/field, never relies on this initializer).
      // `011-reach-80pct-structural-rework` US1: BUT an array's initializer LIST used to be dropped
      // here too, so `int a[4] = {5,6,7,8};` left every cell `.unit` and a later `a[1]` read got
      // `unit` instead of 6 -- silently wrong, hidden only because functions that did this usually
      // also carried a hole elsewhere. Now the listed values are written and (as C guarantees when
      // an initializer list is present) the remaining cells are zeroed; a shape not modelled
      // (nested/designated entries) is an honest hole, never a silent skip. An uninitialized
      // `int a[4];` (RHS `<operator>.alloc`) is unchanged.
      case i: Identifier if aug.isEmpty && boxedArrays.contains(localName(i.name)) &&
                             isOp(rhs, "<operator>.arrayInitializer") =>
        val nm = localName(i.name)
        val n  = boxedArrays(nm)
        val elems = kidsOf(rhs)
        if (elems.size > n || !elems.forall(e => !isOp(e, "<operator>.arrayInitializer") &&
                                                 !isOp(e, "<operator>.assignment")))
          holeS("op:arrayInitializer:boxed-nonsimple")
        else {
          def cell(idx: ujson.Value, v: ujson.Value): ujson.Obj =
            ujson.Obj("k" -> "setDerefIref",
                      "p" -> ujson.Obj("k" -> "irefIndex", "a" -> ujson.Obj("k" -> "name", "v" -> nm), "i" -> idx),
                      "v" -> v)
          val listed = elems.zipWithIndex.map { case (e, ix) => cell(ujson.Obj("k" -> "int", "v" -> ix), expr(e)) }
          val rest   = n - elems.size
          val zeroed: List[ujson.Obj] =
            if (rest <= 0) Nil
            else if (rest <= 64)
              (elems.size until n).toList.map(ix => cell(ujson.Obj("k" -> "int", "v" -> ix), ujson.Obj("k" -> "int", "v" -> 0)))
            else {
              val iv = nm + "$zi"
              List(ujson.Obj("k" -> "assign", "x" -> iv, "e" -> ujson.Obj("k" -> "int", "v" -> elems.size)),
                   ujson.Obj("k" -> "loop",
                             "c" -> ujson.Obj("k" -> "binop", "op" -> "<", "a" -> ujson.Obj("k" -> "name", "v" -> iv),
                                              "b" -> ujson.Obj("k" -> "int", "v" -> n)),
                             "body" -> seqOf(List(
                               cell(ujson.Obj("k" -> "name", "v" -> iv), ujson.Obj("k" -> "int", "v" -> 0)),
                               ujson.Obj("k" -> "assign", "x" -> iv, "e" -> ujson.Obj("k" -> "binop", "op" -> "+",
                                         "a" -> ujson.Obj("k" -> "name", "v" -> iv), "b" -> ujson.Obj("k" -> "int", "v" -> 1)))))))
            }
          seqOf(listed ++ zeroed)
        }
      case i: Identifier if boxedArrays.contains(localName(i.name)) ||
                             boxedStructs.contains(localName(i.name)) =>
        skip
      // `009-reduce-remaining-holes-4`: a LOCAL cursor variable's own single
      // defining assignment (`strCursorParams`'s local-variable generalization,
      // above) -- seeds BOTH halves of the pair at once, since unlike a PARAMETER
      // cursor (already bound before the method's first statement, needing only
      // its `$off` prologue) a local has no value at all until this exact
      // statement runs. `aug.isEmpty` because a cursor local's `+=`/`-=` is
      // already the EARLIER, unchanged case above (`z += n`); by the time THAT
      // case's guard has already failed, `aug` being non-empty here would mean
      // some OTHER augmented op entirely, which `cursorBaseAndOffset` (built only
      // for a plain defining `=`) was never checked against at population time --
      // excluded here defensively even though `strCursorEligible`'s own
      // occurrence-accounting already guarantees a cursor local's only
      // augmented-assignment-shaped occurrences (if any) are `+=`/`-=`, already
      // spoken for by that earlier case. `cursorBaseAndOffset(rhs).isDefined` is
      // guaranteed true here (the population-time filter already required it for
      // ANY name that made it into `strCursorParams` as a local), but is checked
      // again rather than assumed, so a parameter's name (which also lives in
      // `strCursorParams`, but by construction never has a plain-`=` occurrence at
      // all, per `strCursorEligible`'s default `allowDefiningAssign = false`)
      // falls straight through to the ordinary case below instead of matching
      // here vacuously.
      case i: Identifier if aug.isEmpty && strCursorParams.contains(localName(i.name)) &&
                             cursorBaseAndOffset(rhs).isDefined =>
        val nm = localName(i.name)
        val (base, off) = cursorBaseAndOffset(rhs).get
        seqOf(List(ujson.Obj("k" -> "assign", "x" -> nm, "e" -> base),
                   ujson.Obj("k" -> "assign", "x" -> (nm + "$off"), "e" -> off)))
      // `010-reach-90pct-hole-free`: `zOut = z = knownAllocator(...);` -- a C
      // chained assignment, which Joern parses as `zOut = (z = knownAllocator(...))`,
      // a nested `<operator>.assignment` Call as `zOut`'s own RHS -- the SAME
      // shape `cursorBaseAndOffset`'s own passthrough case exists for (the
      // byte-cursor mechanism, a prior push), needed here for the WRITE-CAPABLE
      // one instead. `z`'s OWN nested assignment is found independently by
      // `ptrIrefAllocNames`'s whole-body scan (`m.body.ast.isCall` traverses
      // nested calls, not just top-level statements), so `z` already has a
      // resolved length expression by the time THIS case runs -- but Joern
      // represents the WHOLE chain as one statement (`zOut`'s own; `z`'s
      // assignment is embedded as its RHS, never a separate top-level statement
      // in its own right), so nothing else ever calls `assignTo` for `z` alone.
      // Emitting only `zOut`'s own assignment would leave `z` -- a real name,
      // later read (`charFunc`'s own `zOut - z`) -- UNBOUND entirely in the
      // translated program: C's chained assignment binds BOTH names to the
      // identical value. Confirmed live: `charFunc`'s own `zOut = z =
      // sqlite3_malloc64(...);`. `z` gets the fresh allocation; `zOut` becomes
      // an ordinary bare copy of it -- two sequential statements, not two
      // allocations.
      case i: Identifier if aug.isEmpty && chainedAllocInnerName(rhs).isDefined =>
        val innerNm = chainedAllocInnerName(rhs).get
        val lenE = expr(ptrIrefAllocNames(innerNm))
        seqOf(List(
          ujson.Obj("k" -> "assign", "x" -> innerNm,
                    "e" -> ujson.Obj("k" -> "irefIndex",
                                     "a" -> ujson.Obj("k" -> "boxArray", "n" -> lenE),
                                     "i" -> ujson.Obj("k" -> "int", "v" -> 0))),
          ujson.Obj("k" -> "assign", "x" -> localName(i.name), "e" -> ujson.Obj("k" -> "name", "v" -> innerNm))
        ))
      // `010-reach-90pct-hole-free`: `t`'s own single defining assignment IS the
      // `knownAllocator(...)` call `ptrIrefAllocNames` recognized -- translated as
      // a fresh runtime-sized allocation immediately followed by an address-of-
      // element-0, rather than the ordinary external-call translation (which
      // would otherwise dynamically hole `t` outright the moment the program
      // actually ran, since Core never executes an unresolved call -- see
      // `ptrIrefAllocNames`'s own doc comment for why that reasoning does NOT
      // excuse `t`'s own value here). `aug.isEmpty` for the same reason the
      // cursor case just above requires it: a `+=`/`-=` on a freshly-allocated
      // name is not a defining assignment at all and belongs to whatever
      // ordinary case handles pointer `+=` elsewhere in this dispatch.
      case i: Identifier if aug.isEmpty && ptrIrefAllocNames.contains(localName(i.name)) =>
        val nm = localName(i.name)
        val lenE = expr(ptrIrefAllocNames(nm))
        // Spec 011 W2: a byte buffer (`char *z = malloc(n)`) is an array of n 1-byte elements.
        val buf = ujson.Obj("k" -> "boxArray", "n" -> lenE)
        ujson.Obj("k" -> "assign", "x" -> nm,
                  "e" -> ujson.Obj("k" -> "irefIndex",
                                   "a" -> (if (bytePtrExpr(i)) ujson.Obj("k" -> "tagElem", "a" -> buf, "size" -> 1) else buf),
                                   "i" -> ujson.Obj("k" -> "int", "v" -> 0)))
      case i: Identifier =>
        // At module scope, for a name a `global` statement rebound, or (C-like
        // files) a name that's a recognized file-scope global and not a local/
        // parameter of THIS method, an assignment writes the module-level frame
        // rather than creating a local -- see `isGlobalWrite`'s own doc comment.
        bindName(localName(i.name), combine(bindingRead(localName(i.name))))
      // `*p = v` where `p` is PROVABLY, for its whole lifetime in this method, an
      // alias of one specific boxed local (`ptrAliases`), OR (Increment B) `p` is
      // itself a parameter verified closed (`closedOutParams`) -- the write-side
      // counterpart of the read case in `callExpr`'s `<operator>.indirection`
      // handling. Checked BEFORE the generic `<operator>`-prefixed catch-all below,
      // which still fires (unchanged `assign:lhs:indirection`) for every `*p` this
      // cannot prove safe. `ptrAliases.getOrElse(nm, nm)` reads as: if `nm` aliases
      // some OTHER boxed local, write through that; otherwise (must be because the
      // guard's `closedOutParams` branch matched) `nm` itself already IS the ref.
      // `006-reduce-remaining-holes`, Story 5: `*p = v`, `p` PROVABLY holding an
      // interior pointer VALUE for its whole lifetime (`ptrIrefNames`) -- write
      // side of `callExpr`'s matching `<operator>.indirection` read case. `p`
      // itself is unboxed, so this writes straight through its own binding.
      // `010-reach-90pct-hole-free`: generalized from a bare-name-only check to
      // `isIrefExpr` -- see `callExpr`'s matching READ-side case (and
      // `isIrefExpr`'s own doc comment) for the full reasoning; `pRef` built
      // via `expr(kidsOf(c)(0))` rather than a hand-constructed name reference
      // is what makes this general, since `setDerefIref` takes an arbitrary
      // `Expr`. `pRef` is computed ONCE and reused for both the pointer AND
      // the read-half of `combine`'s own augmented-assignment expansion, so an
      // impure pointer expression (only possible via a ternary branch's own
      // impurity, everything else `isIrefExpr` admits is pure) is never
      // double-evaluated -- matching this file's own established discipline
      // for exactly this hazard elsewhere (`assign:aug-impure-target`/
      // `-receiver`).
      case c: Call if callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 &&
                       isIrefExpr(kidsOf(c)(0)) &&
                       (aug.isEmpty || reevaluable(kidsOf(c)(0))) =>
        val pRef = expr(kidsOf(c)(0))
        ujson.Obj("k" -> "setDerefIref", "p" -> pRef,
                  "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> pRef)))
      case c: Call if callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 &&
                       rawLocalOrParamName(kidsOf(c)(0)).map(localName)
                         .exists(n => ptrAliases.contains(n) || closedOutParams.contains(n)) =>
        val nm = rawLocalOrParamName(kidsOf(c)(0)).map(localName).get
        val target = ptrAliases.getOrElse(nm, nm)
        ujson.Obj("k" -> "setField", "r" -> boxRef(target), "f" -> "v",
                  "v" -> combine(boxField(target)))
      case fa if asField(fa).isDefined =>
        val (r, f) = asField(fa).get
        if (aug.isDefined && !reevaluable(r)) holeS("assign:aug-impure-receiver")
        else {
          val re = beforeRhs(expr(r))
          ujson.Obj("k" -> "setField", "r" -> re, "f" -> f,
                    "v" -> combine(ujson.Obj("k" -> "field", "a" -> re, "f" -> f)))
        }
      // `009-reduce-remaining-holes-4`: `p[i] = v`, `p` a `ptrIrefNames`-tracked
      // plain pointer -- write-side counterpart of `callExpr`'s matching read
      // case (this same push; see its own doc comment for the cross-session bug
      // report and the full reasoning). Without this, `p[i] = v` fell to the
      // generic `asIndex` case below, emitting `Stmt.setIndex` against `p` read
      // as an ordinary VALUE -- `setIndex`'s own value-semantics-container model
      // has no case for a `.iref` receiver either, so this was the identical
      // silent-wrong-at-runtime gap as the read side, just for a write. Checked
      // BEFORE the boxed-array case just below (never the same name).
      //
      // `010-reach-90pct-hole-free`: hardened after a real, live-caught
      // regression (`unistrFunc`'s own `zOut[j++] = c;`, newly reached once
      // `ptrIrefAllocNames` widened how many names populate `ptrIrefNames`) --
      // the original version read the index via plain `expr(b)`, with no prelude
      // threading at all, so an IMPURE index (`j++`) got embedded inline as a
      // VALUE-producing sub-expression, a shape this file's own post/pre-
      // increment translation only supports at STATEMENT position -- surfacing
      // as a brand-new `op:postIncrement:value` hole exactly where `j++` sat,
      // regressing a case that used to work (before `zOut` was `ptrIrefNames`-
      // tracked at all, it fell through to the generic `asIndex` case below,
      // which already threads `exprV`/`indexPrelude` correctly). For a PLAIN
      // assignment, safe to thread the identical `exprV`/`indexPrelude`
      // machinery that generic case already uses (`p` itself is a bare name,
      // always pure; only `b` can be impure, and it is read exactly once either
      // way). For an AUGMENTED one (`p[j++] += v`), `combine` reads `p` a SECOND
      // time (once for the read side, once for the write) -- re-evaluating an
      // impure `b` a second time -- so this matches this file's own established
      // `assign:aug-impure-target` discipline (the generic `asIndex` case's
      // sibling above) rather than silently double-evaluating it.
      // `010-reach-90pct-hole-free`: generalized from a bare-name-only check
      // to `isIrefExpr` (`isIrefExpr`'s own doc comment has the full
      // reasoning) -- `a` built via `expr(a)` rather than a hand-constructed
      // name reference, so `(p + n)[i] = v`/`(cond ? x : y)[i] = v` are now
      // recognized too, not just a bare tracked identifier. `aug.isDefined &&
      // !pureNode(a)` guards the SAME double-evaluation hazard `b`'s own
      // check just below guards (this file's established `assign:aug-impure-
      // .../-receiver` discipline) -- a bare name is always pure, so this is
      // a no-op for the original case and only actually excludes a genuinely
      // impure RECEIVER expression admitted by the new arithmetic/ternary
      // shapes.
      case ia if asIndex(ia).isDefined && isIrefExpr(asIndex(ia).get._1) &&
                 (aug.isEmpty || reevaluable(asIndex(ia).get._1)) =>
        val (a, b) = asIndex(ia).get
        if (aug.isDefined && !reevaluable(b)) holeS("assign:aug-impure-target")
        else {
          val (pb, be) = exprV(b)
          indexPrelude = pb
          val p = ujson.Obj("k" -> "binop", "op" -> "+", "a" -> expr(a), "b" -> be)
          ujson.Obj("k" -> "setDerefIref", "p" -> p,
                    "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> p)))
        }
      // `006-reduce-remaining-holes`, Story 5: `a[i] = v`, `a` a recognized boxed
      // array -- write side of `callExpr`'s matching `indexOps` read case.
      // Checked BEFORE the generic `asIndex` case just below.
      case ia if asIndex(ia).isDefined &&
                 rawLocalOrParamName(asIndex(ia).get._1).map(localName).exists(boxedArrays.contains) =>
        val (a, b) = asIndex(ia).get
        val arrName = rawLocalOrParamName(a).map(localName).get
        val p = ujson.Obj("k" -> "irefIndex", "a" -> ujson.Obj("k" -> "name", "v" -> arrName),
                          "i" -> expr(b))
        ujson.Obj("k" -> "setDerefIref", "p" -> p,
                  "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> p)))
      // `009-reduce-remaining-holes-4`: `s.arr[i] = v`/`p->arr[i] = v` -- the
      // PLAIN (non-address-of) write-side counterpart of the `structArrIref`
      // case `callExpr`'s own `<operator>.addressOf` dispatch already has (this
      // same push). Reuses the IDENTICAL two eligibility helpers -- no new
      // analysis, just the write side of the SAME already-verified mechanism.
      case ia if asIndex(ia).isDefined &&
                 (boxedStructArrayIndexOperand(ia).isDefined || pointerStructArrayIndexOperand(ia).isDefined) =>
        val (structName, f, idxNode) =
          boxedStructArrayIndexOperand(ia).orElse(pointerStructArrayIndexOperand(ia)).get
        val p = ujson.Obj("k" -> "irefIndex",
                          "a" -> ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> structName), "f" -> f),
                          "i" -> expr(idxNode))
        ujson.Obj("k" -> "setDerefIref", "p" -> p,
                  "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> p)))
      // `xs[lo:hi:st] = v`. An augmented form (`xs[1:3] += [9]`) reads the slice, extends
      // the fresh copy, and writes it back -- three steps this lowering does not spell
      // out, so it stays a hole rather than being approximated.
      case sl if asSlice(sl).isDefined && pyFile =>
        val (recv, bounds) = asSlice(sl).get
        if (aug.isDefined) holeS("assign:aug-slice")
        else if (bounds.size != 3) holeS("op:slice-shape")
        else {
          val (pa, ae) = exprV(recv)
          val bs = bounds.map(sliceBoundV)
          indexPrelude = pa ++ bs.flatMap(_._1)
          ujson.Obj("k" -> "setSlice", "r" -> ae, "lo" -> bs(0)._2, "hi" -> bs(1)._2,
                    "st" -> bs(2)._2, "v" -> rhsE)
        }
      // `011-reach-80pct-structural-rework` US1: `p[i] = v` / `p[i] op= v` on a POINTER-typed `p`
      // with no static provenance proof: `*(p + i) = v` through the run-time pointer dispatch.
      // Both `a` and `b` are read once for a plain assignment; an augmented one reads the target
      // twice, so it needs both pure (the same rule as the generic `setIndex` case just below).
      case ia if asIndex(ia).isDefined && genericPointerIndex(asIndex(ia).get._1) &&
                 (aug.isEmpty || (reevaluable(asIndex(ia).get._1) && reevaluable(asIndex(ia).get._2))) =>
        val (a, b) = asIndex(ia).get
        val (pb, be) = exprV(b)
        indexPrelude = pb
        val pRef = ujson.Obj("k" -> "irefIndex", "a" -> expr(a), "i" -> be)
        ujson.Obj("k" -> "setDerefIref", "p" -> pRef,
                  "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> pRef)))
      case ia if asIndex(ia).isDefined && aug.isDefined =>
        val (a, b) = asIndex(ia).get
        if (!(reevaluable(a) && reevaluable(b))) holeS("assign:aug-impure-target")
        else {
          val ae = beforeRhs(expr(a)); val be = beforeRhs(expr(b))
          ujson.Obj("k" -> "setIndex", "r" -> ae, "i" -> be,
                    "v" -> combine(ujson.Obj("k" -> "index", "a" -> ae, "b" -> be)))
        }
      // Plain (non-augmented) form of the case just above: no double-evaluation
      // risk (`combine` never forces its lazy argument when `aug` is `None`, so
      // `a`/`b` are each read exactly once either way), so this is free to thread
      // a prelude through `exprV` rather than requiring purity outright -- see
      // `indexPrelude`'s own doc comment above for why SQLite's `arr[i++] = v`
      // idiom needed exactly this.
      case ia if asIndex(ia).isDefined =>
        val (a, b) = asIndex(ia).get
        val (pa, ae) = exprV(a)
        val (pb, be) = exprV(b)
        indexPrelude = pa ++ pb
        ujson.Obj("k" -> "setIndex", "r" -> ae, "i" -> be, "v" -> rhsE)
      // `011-reach-80pct-structural-rework` US1: `*p = v` with NO static provenance proof (the
      // cases above all needed one) but a scalar/pointer pointee: emit `setDerefIref`, which now
      // accepts an interior pointer or a scalar-box `ref` and is stuck otherwise. Last resort, so
      // every translation that already existed is unchanged. `pRef` is evaluated once and reused
      // for the read half of an augmented assignment, and an impure pointer expression is refused
      // for `+=`-style forms (the same double-evaluation rule as the `isIrefExpr` case).
      case c: Call if callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 &&
                       genericScalarPointer(kidsOf(c)(0)) &&
                       (aug.isEmpty || pureNode(kidsOf(c)(0))) =>
        val pRef = expr(kidsOf(c)(0))
        ujson.Obj("k" -> "setDerefIref", "p" -> pRef,
                  "v" -> combine(ujson.Obj("k" -> "derefIref", "p" -> pRef)))
      case c: Call if callName(c).startsWith("<operator>") =>
        holeS("assign:lhs:" + callName(c).stripPrefix("<operator>."))
      case other => holeS("assign:lhs:" + other.label)
    }
    seqOf(targetPrelude ++ prelude ++ indexPrelude :+ core)
  }

  /** `global a, b` — the names it rebinds. */
  def globalDeclNames(u: Unknown): List[String] =
    u.code.trim.stripPrefix("global").split(",").map(_.trim).filter(_.nonEmpty).toList

  /** The names a `nonlocal x, y` statement declares. Separate from `globalDeclNames`
    * because that one strips the literal prefix `global`, which leaves `nonlocal x` as
    * the name `"nonlocal x"` -- silently, and the caller then decides the name is not
    * boxed and keeps a hole that should have gone away. */
  def nonlocalDeclNames(u: Unknown): List[String] =
    u.code.trim.stripPrefix("nonlocal").split(",").map(_.trim).filter(_.nonEmpty).toList

  /** `++x` / `x++` / `--x` / `x--` as a **statement**.
    *
    * With the value discarded, all four are `x = x ± 1`, and prefix and postfix are
    * indistinguishable — this is the ordinary desugaring, not an approximation.
    *
    * Two things it refuses. A **pointer** target is not `p = p + 1`: C scales by
    * `sizeof(*p)`, Core has no sizes, and `p + 1` on a `char*` is only accidentally right
    * (`sizeof(char) == 1`). Writing the accidental case and holing the rest would put a
    * silent type dependency into the translation, so every pointer target holes — the
    * same rule `cstr:pointer-arith` already applies to `p += n`. And an **impure**
    * target holes, because the desugaring evaluates the target twice; that is
    * `assign:aug-impure-*`'s rule, applied here for the same reason. */
  def incrStmt(tgt: AstNode, op: String, opName: String): ujson.Obj = {
    val one = ujson.Obj("k" -> "int", "v" -> ujson.Num(1.0))
    def bump(cur: ujson.Obj): ujson.Obj =
      narrowAssignment(tgt, typedBinop(op, tgt, tgt, cur, one))
    // `006-reduce-remaining-holes`, Story 5: `p++`/`p--`, `p` PROVABLY holding an
    // interior pointer VALUE for its whole lifetime (`ptrIrefNames`) -- checked
    // BEFORE the general pointer-target guard just below, which exists precisely
    // because Core cannot scale plain `+1` by `sizeof(*p)` for an ORDINARY
    // pointer; an interior pointer needs no such scaling (`applyBinop`'s new
    // `Val.iref`+`Val.int` arm is already element-indexed, not byte-based), so
    // this is the ordinary, unboxed-identifier bump `incrStmt` already applies to
    // any other scalar local -- `p`'s own binding holds the value directly.
    if (rawLocalOrParamName(tgt).map(localName).exists(ptrIrefNames.contains)) {
      val nm = rawLocalOrParamName(tgt).map(localName).get
      bindName(nm, bump(ujson.Obj("k" -> "name", "v" -> nm)))
    }
    // `009-reduce-remaining-holes-4`: `z++`/`z--`, `z` a tracked byte cursor
    // (`strCursorParams`) -- bumps `z$off`, an ordinary integer local, leaving `z`'s
    // own binding (the original string) untouched. Checked before the general
    // pointer-target guard just below for the identical reason `ptrIrefNames` is:
    // `isCString(tgt)` would otherwise hole this immediately.
    else if (rawLocalOrParamName(tgt).map(localName).exists(strCursorParams.contains)) {
      val offNm = rawLocalOrParamName(tgt).map(localName).get + "$off"
      ujson.Obj("k" -> "assign", "x" -> offNm, "e" -> ujson.Obj("k" -> "binop", "op" -> offsetOp(op),
        "a" -> ujson.Obj("k" -> "name", "v" -> offNm), "b" -> one))
    }
    // `011-reach-80pct-structural-rework` US1: `p++`/`p--` on a plain (unboxed) local or parameter
    // that is a typed NON-BYTE pointer: an element step, `p = p +/- 1`. `applyBinop` steps an
    // interior pointer by elements and is stuck (a dynamic hole) on a string, a null or a struct
    // object. Byte pointers keep the refusal below (see `byteLikePointer`).
    else if (isPointerType(staticTypeOf(tgt)) && !isCString(tgt) && !byteLikePointer(staticTypeOf(tgt)) &&
             rawLocalOrParamName(tgt).exists(raw => !boxedLocals.contains(localName(raw)))) {
      val nm = rawLocalOrParamName(tgt).map(localName).get
      val k = if (isGlobalWrite(nm)) "setGlobal" else "assign"
      ujson.Obj("k" -> k, "x" -> nm, "e" -> bump(ujson.Obj("k" -> "name", "v" -> nm)))
    }
    // Spec 011 W2: `p++`/`p--` on a byte pointer held in a plain local, parameter or field:
    // `p = ptrAdd(p, +-1, 1)`, checked at run time against the array it points into.
    else if (bytePtrExpr(tgt) && rawLocalOrParamName(tgt).exists(raw => !boxedLocals.contains(localName(raw)))) {
      val nm = rawLocalOrParamName(tgt).map(localName).get
      val k = if (isGlobalWrite(nm)) "setGlobal" else "assign"
      ujson.Obj("k" -> k, "x" -> nm, "e" -> ptrAddE(nameE(nm), intLit(if (op == "-") -1 else 1), 1))
    }
    else if (bytePtrExpr(tgt) && asField(tgt).exists(fa => reevaluable(fa._1))) {
      val (r, f) = asField(tgt).get
      ujson.Obj("k" -> "setField", "r" -> expr(r), "f" -> f,
                "v" -> ptrAddE(ujson.Obj("k" -> "field", "a" -> expr(r), "f" -> f), intLit(if (op == "-") -1 else 1), 1))
    }
    else if (isPointerType(staticTypeOf(tgt)) || isCString(tgt)) holeS("op:" + opName + ":pointer")
    else tgt match {
      // `003-box-address-taken-locals`: `x++`/`x--` on a boxed local, same rewrite as
      // a plain write (`assignTo`'s matching case) -- `x`'s own binding holds the ref,
      // not the value, so the bump has to go through the box's field.
      case i: Identifier if isBoxed(localName(i.name)) =>
        val nm = localName(i.name)
        ujson.Obj("k" -> "setField", "r" -> boxRef(nm), "f" -> "v", "v" -> bump(boxField(nm)))
      case i: Identifier =>
        bindName(localName(i.name), bump(bindingRead(localName(i.name))))
      case fa if asField(fa).isDefined =>
        val (r, f) = asField(fa).get
        if (!reevaluable(r)) holeS("op:" + opName + ":impure-receiver")
        else ujson.Obj("k" -> "setField", "r" -> expr(r), "f" -> f,
                       "v" -> bump(ujson.Obj("k" -> "field", "a" -> expr(r), "f" -> f)))
      case ia if asIndex(ia).isDefined =>
        val (a, b) = asIndex(ia).get
        // Spec 011 T065: an element that lives in a heap box -- a boxed local array, a
        // struct's array field, a typed pointer's target -- is reached through its interior
        // pointer and written with `setDerefIref`, exactly as `assignTo`'s matching cases
        // do for `a[i] += 1`. Core's `setIndex` cannot write a box, so the old generic case
        // below translated `c[j]++` on a boxed array into a guaranteed run-time hole.
        val boxedLoc: Option[ujson.Obj] =
          if (rawLocalOrParamName(a).map(localName).exists(boxedArrays.contains))
            Some(ujson.Obj("k" -> "irefIndex",
                           "a" -> ujson.Obj("k" -> "name", "v" -> rawLocalOrParamName(a).map(localName).get),
                           "i" -> expr(b)))
          else boxedStructArrayIndexOperand(ia).orElse(pointerStructArrayIndexOperand(ia)) match {
            case Some((structName, f, idxNode)) =>
              Some(ujson.Obj("k" -> "irefIndex",
                             "a" -> ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> structName), "f" -> f),
                             "i" -> expr(idxNode)))
            case None if genericPointerIndex(a) =>
              Some(ujson.Obj("k" -> "irefIndex", "a" -> expr(a), "i" -> expr(b)))
            case None => None
          }
        if (!(reevaluable(a) && reevaluable(b))) holeS("op:" + opName + ":impure-target")
        else boxedLoc match {
          case Some(loc) =>
            ujson.Obj("k" -> "setDerefIref", "p" -> loc, "v" -> bump(ujson.Obj("k" -> "derefIref", "p" -> loc)))
          case None =>
            ujson.Obj("k" -> "setIndex", "r" -> expr(a), "i" -> expr(b),
                      "v" -> bump(ujson.Obj("k" -> "index", "a" -> expr(a), "b" -> expr(b))))
        }
      // `++*p` — the target is a dereference, which is the location model Core lacks.
      case _ => holeS("op:" + opName + ":unsupported-target")
    }
  }

  // ---- `006-reduce-remaining-holes`, Story 3: assignment/increment as a VALUE ----
  //
  // `valueOf`'s prelude-threading pattern (research.md §3), generalised into a proper
  // recursive helper reachable from every expression position, not just `return`/an
  // assignment's own RHS.

  /** Walk a `seqOf`-built right-nested `seq` chain to its innermost statement. */
  @tailrec def tailStmt(v: ujson.Obj): ujson.Obj =
    if (v.value.get("k").exists(_.str == "seq")) tailStmt(v("b").obj) else v

  /** If `write` (as built by `assignTo`/`incrStmt`) is, at its core, a hole statement
    * for any of THEIR OWN internal reasons (an impure receiver/target, a `char*`
    * pointer target, an unsupported target shape, ...), the label -- so callers can
    * surface it as an `Expr.hole` with the identical text, rather than trusting a
    * write that never actually happened. */
  def holeLabelOf(write: ujson.Obj): Option[String] = {
    val t = tailStmt(write)
    if (t.value.get("k").exists(_.str == "holeS")) Some(t("label").str) else None
  }

  /** The current-value READ expression for an assignment/increment target, mirroring
    * exactly what `assignTo`/`incrStmt` read internally: a boxed local's field, an
    * ordinary name, or a field/index read. `None` for a target shape neither
    * translates to a plain write at all (e.g. `*p`). */
  def targetReadExpr(lhs: AstNode): Option[ujson.Obj] = lhs match {
    case i: Identifier =>
      val nm = localName(i.name)
      Some(if (isBoxed(nm)) boxField(nm) else bindingRead(nm))
    case fa if asField(fa).isDefined =>
      val (r, f) = asField(fa).get
      Some(ujson.Obj("k" -> "field", "a" -> expr(r), "f" -> f))
    // `009-reduce-remaining-holes-4`: consistent with `assignTo`'s/`callExpr`'s
    // own `ptrIrefNames` read (this same push) -- a plain `index` read would
    // silently mistranslate identically to the `boxedArrays` case just below.
    case ia if asIndex(ia).isDefined && isIrefExpr(asIndex(ia).get._1) =>
      val (a, b) = asIndex(ia).get
      Some(ujson.Obj("k" -> "derefIref", "p" -> ujson.Obj("k" -> "binop", "op" -> "+",
        "a" -> expr(a), "b" -> expr(b))))
    // `006-reduce-remaining-holes`, Story 5: consistent with `assignTo`'s/
    // `callExpr`'s own boxed-array read -- a plain `index` read would silently
    // mistranslate (Core's `Expr.index` does not accept a `Val.iref` receiver).
    case ia if asIndex(ia).isDefined &&
               rawLocalOrParamName(asIndex(ia).get._1).map(localName).exists(boxedArrays.contains) =>
      val (a, b) = asIndex(ia).get
      val arrName = rawLocalOrParamName(a).map(localName).get
      Some(ujson.Obj("k" -> "derefIref", "p" -> ujson.Obj("k" -> "irefIndex",
        "a" -> ujson.Obj("k" -> "name", "v" -> arrName), "i" -> expr(b))))
    // `009-reduce-remaining-holes-4`: `s.arr[i] = v`/`p->arr[i] = v` used AS A
    // VALUE -- consistent with `assignTo`'s/`callExpr`'s own struct-array-field
    // read (this same push); without this, a successful WRITE through this
    // mechanism still fell through to `op:assignment`'s generic hole purely
    // because this function couldn't construct the read-back.
    case ia if asIndex(ia).isDefined &&
               (boxedStructArrayIndexOperand(ia).isDefined || pointerStructArrayIndexOperand(ia).isDefined) =>
      val (structName, f, idxNode) =
        boxedStructArrayIndexOperand(ia).orElse(pointerStructArrayIndexOperand(ia)).get
      Some(ujson.Obj("k" -> "derefIref", "p" -> ujson.Obj("k" -> "irefIndex",
        "a" -> ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> structName), "f" -> f),
        "i" -> expr(idxNode))))
    case ia if asIndex(ia).isDefined =>
      val (a, b) = asIndex(ia).get
      Some(ujson.Obj("k" -> "index", "a" -> expr(a), "b" -> expr(b)))
    // `009-reduce-remaining-holes-4` US4: `*p = v` used AS A VALUE (`if ((*p =
    // compute()) != 0)`) -- `assignAsValue`'s own `proceed()` already lets
    // `assignTo` write through `p` via `expr()`'s established `ptrIrefNames`/
    // `ptrAliases`/`closedOutParams` machinery just fine (this is not a new
    // write path), but reading the value straight back had no case here at
    // all, so a write that succeeded still fell through to `op:assignment`'s
    // generic hole purely because THIS function couldn't construct the read.
    // Mirrors `expr()`'s own matching `<operator>.indirection` read case
    // exactly -- same precedence (`ptrIrefNames` first, since `p` there reads
    // straight through its own binding; `ptrAliases`/`closedOutParams` after,
    // via `boxField`), reused rather than duplicated.
    case c: Call if callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 =>
      if (isIrefExpr(kidsOf(c)(0)))
        Some(ujson.Obj("k" -> "derefIref", "p" -> expr(kidsOf(c)(0))))
      else {
        val nm = rawLocalOrParamName(kidsOf(c)(0)).map(localName)
        nm.flatMap(ptrAliases.get).orElse(nm.filter(closedOutParams.contains)).map(boxField)
      }
    case _ => None
  }

  /** A name no source program can spell, so it can never collide with a real local —
    * used only to carry a postfix increment/decrement's PRE-bump value across the
    * bump statement (`Env.set` binds any name; no prior declaration is needed). */
  def freshExprVTemp(): String = { val n = "$exprV$" + exprVTempCounter; exprVTempCounter += 1; n }

  /** The part of a method full name before its name: its owner -- the package of a
    * top-level function, the class/object/enum/companion a member belongs to. The name
    * stops at the first `:`, where the signature starts: the signature's types carry
    * dots of their own (`via:int(r.Sums)`, `twice:int(java.lang.String)`), so the last
    * dot of the whole full name would land inside one. */
  def ownerOf(fn: String): Option[String] = {
    val head = fn.takeWhile(_ != ':')
    val i = head.lastIndexOf('.')
    if (i > 0) Some(head.substring(0, i)) else None
  }

  // jssrc2cpg retains the implicit `this` parameter on ordinary functions and
  // provides its argument at index 0. Keep that slot at resolved named calls;
  // dropping it shifts every explicit argument into the preceding parameter.
  // Method/constructor calls retain their separate receiver convention.
  // kotlin2cpg materializes the implicit receiver the same way: `one(by)` and
  // `this.one(by)` are both a `this` identifier at argument index 0, so the same
  // threading fills the callee's `this` parameter for a member of the exported
  // method's own class, object, enum or companion, however the source spelled the
  // call (an explicit `o.one(by)` passes `o`). The resolved-call branch keeps only
  // index >= 1, so without this the callee bound `this` to the first real argument.
  // Everything else is unchanged: the owner check keeps a class reaching its companion
  // out (the frontend puts the class instance there, not the singleton), a qualified
  // `Obj.one()` has a TYPE_REF there, not an identifier, and top-level and extension
  // calls have no index-0 child at all.
  def namedCallReceiver(c: Call): Option[AstNode] =
    // `this` is no longer a parameter of the exported function (see `exportName`'s
    // `params`), so argument 0 must NOT be threaded in as a positional any more: it
    // would land on the first real parameter. A named call in JavaScript binds no
    // receiver (`this` is `undefined` in strict mode / the global object otherwise --
    // ECMA-262 §10.2.1.2 OrdinaryCallBindThis), and Core's `applyFunc … none` is that.
    if (jsLikeFile) None
    else if (numericFamily == "js" && methodByName.get(c.methodFullName).exists(
          _.parameter.exists(p => p.index == 0 && p.name == "this")))
      kidsOf(c).find(aidx(_) == 0)
    else if (ktFile && methodByName.get(c.methodFullName).exists(_.name != "<init>") &&
             ownerOf(c.methodFullName).exists(o => ownerOf(c.method.fullName).contains(o)))
      kidsOf(c).find(k => aidx(k) == 0 && k.isInstanceOf[Identifier])
    else None

  /** The receiver of a Java INSTANCE call to a method outside the corpus
    * (`s.length()`, `cs.charAt(i)`, `xs.add(x)`): javasrc2cpg puts the receiver at
    * argument index 0 and marks the call `DYNAMIC_DISPATCH` (JLS §15.12.4.4, the method is
    * looked up in the receiver's run-time class). The generic call branch used to keep only
    * `argumentIndex >= 1`, so `s.length()` became `call "length" []` with no receiver at
    * all, and a receiver that was itself a field read (`this.name.length()`) was misread
    * by `asField` as a call of a method NAMED `name` on `this`. Such a call is now an
    * `mcall` on the receiver, which Core dispatches on the receiver's value: a `.str`
    * reaches the `java.lang.String` table (`Stdlib.javaStringMethod`), an object its class.
    * Static calls (`Integer.parseInt(s)`: index 0 is the class name, `STATIC_DISPATCH`),
    * `super.m()` (also `STATIC_DISPATCH`), constructors and calls that resolve to a corpus
    * method (`methodByName`, emitted by their exact signature as before) are unchanged. */
  def javaReceiver(c: Call): Option[AstNode] =
    // Kotlin too: kotlin2cpg gives a member call on a platform or library type
    // (`xs.isEmpty()`, `x.toString()`, `m.get(k)`) the same shape, and it was `call "isEmpty" []`
    // -- the receiver dropped, the name resolved as a free function. The JVM runs the
    // member of the receiver's class (`kotlin.collections.List` IS `java.util.List`,
    // `kotlin.String` IS `java.lang.String`), which is what `mcall` dispatches to.
    if ((javaFile || ktFile) && c.dispatchType == "DYNAMIC_DISPATCH" && c.name.nonEmpty &&
        !c.name.startsWith("<") && !methodByName.contains(c.methodFullName))
      kidsOf(c).find(aidx(_) == 0)
    else None

  /** FR-005/FR-008: an assignment (plain or augmented) reached in expression
    * position. On a provably pure target, the write is `assignTo` verbatim and the
    * value is a fresh READ of the target after the write -- deliberately NOT a
    * second evaluation of `rhs` itself, even for a plain assignment: `rhs` may be
    * impure (a call), and `assignTo`'s own write already evaluates it exactly once
    * as part of computing what to store, so reusing that RHS expression node again
    * here would evaluate it a SECOND time -- the double-evaluation FR-008 exists to
    * rule out, just relocated to the wrong side of the assignment. Reading the
    * target back is sound because the target is provably pure (gated below): the
    * same location is written and re-read, once each. An impure target keeps a hole
    * under `assignTo`'s own aug-impure label for a field/index target, or today's
    * existing generic `op:assignment`/`op:<op>` label for any other shape `assignTo`
    * was never going to attempt in the first place. */
  def assignAsValue(lhs: AstNode, rhs: AstNode, aug: Option[String],
                     genericLabel: String): (List[ujson.Obj], ujson.Obj) = {
    def proceed(): (List[ujson.Obj], ujson.Obj) = {
      val write = assignTo(lhs, rhs, aug)
      holeLabelOf(write) match {
        case Some(label) => (Nil, hole(label))
        case None         => (List(write), targetReadExpr(lhs).getOrElse(hole(genericLabel)))
      }
    }
    lhs match {
      // `009-reduce-remaining-holes-4`: `z += n`/`z++` used AS A VALUE, `z` a
      // tracked byte cursor (`strCursorParams`) -- refused rather than guessed.
      // `assignTo`'s own matching case correctly performs the SIDE EFFECT
      // (`z$off := z$off ± n`), but there is no single Core value that honestly
      // represents "the pointer after advancing" under this representation (`z`
      // itself never changes, and this file does not reify a pointer value at
      // all here, only the separate offset) -- `targetReadExpr`'s plain-Identifier
      // case would otherwise silently hand back `z`'s ORIGINAL, unmoved string
      // content as if it were the answer. Checked before the generic `Identifier`
      // case below, which would otherwise reach exactly that silent-wrong path.
      case i: Identifier if strCursorParams.contains(localName(i.name)) =>
        (Nil, hole(genericLabel))
      case _: Identifier               => proceed()
      case fa if asField(fa).isDefined =>
        if (reevaluable(asField(fa).get._1)) proceed() else (Nil, hole("assign:aug-impure-receiver"))
      case ia if asIndex(ia).isDefined =>
        val (a, b) = asIndex(ia).get
        if (reevaluable(a) && reevaluable(b)) proceed() else (Nil, hole("assign:aug-impure-target"))
      // `009-reduce-remaining-holes-4`: `*p = v` used AS A VALUE. `targetReadExpr`
      // already has its own matching case for exactly this shape (added earlier
      // this same feature, its own doc comment says so explicitly) and
      // `assignTo` (called by `proceed()` below) already writes through `p` via
      // the established `ptrIrefNames`/`ptrAliases`/`closedOutParams` machinery
      // -- but this dispatch itself never had a case admitting the shape in the
      // first place, so every one fell through to the generic hole below
      // WITHOUT EVER TRYING either already-built path, leaving both dead code
      // for this one shape. Gated on purity of `p` itself (a bare name/parameter
      // read, so always pure in practice), matching the SAME impure-receiver
      // discipline the `asField`/`asIndex` cases just above already apply.
      case c: Call if callName(c) == "<operator>.indirection" && kidsOf(c).size == 1 =>
        if (reevaluable(kidsOf(c).head)) proceed() else (Nil, hole("assign:aug-impure-target"))
      case _ => (Nil, hole(genericLabel))
    }
  }

  /** FR-006/FR-007/FR-008: `++x`/`x++`/`--x`/`x--` reached in expression position.
    * Prefix yields the POST-bump value (a fresh read after `incrStmt`'s write, sound
    * under the same pure-target reasoning as the augmented-assignment case above);
    * postfix yields the PRE-bump value, captured into a fresh temporary immediately
    * before the bump runs, since Core's evaluator has no way to look "backwards"
    * past a statement it already ran. Reuses `incrStmt` verbatim for the bump/write
    * itself -- no new arithmetic. */
  def incrAsValue(tgt: AstNode, op: String, opName: String,
                  postfix: Boolean): (List[ujson.Obj], ujson.Obj) = {
    val genericLabel = "op:" + opName + ":value"
    def proceed(): (List[ujson.Obj], ujson.Obj) = {
      val write = incrStmt(tgt, op, opName)
      holeLabelOf(write) match {
        case Some(label) => (Nil, hole(label))
        case None =>
          val cur = targetReadExpr(tgt).getOrElse(hole(genericLabel))
          if (postfix) {
            val tmp = freshExprVTemp()
            (List(ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> cur), write),
             ujson.Obj("k" -> "name", "v" -> tmp))
          } else (List(write), cur)
      }
    }
    tgt match {
      // `009-reduce-remaining-holes-4`: `z++`/`z--` used AS A VALUE, `z` a tracked
      // byte cursor -- same refusal, and the same reason, as `assignAsValue`'s own
      // matching case just above: there is no single Core value honestly
      // representing "the pointer after advancing" here, and `targetReadExpr`'s
      // plain-Identifier case would otherwise silently hand back `z`'s ORIGINAL
      // string content for either the pre- or post-bump "value".
      case i: Identifier if strCursorParams.contains(localName(i.name)) =>
        (Nil, hole(genericLabel))
      case _: Identifier               => proceed()
      case fa if asField(fa).isDefined =>
        if (reevaluable(asField(fa).get._1)) proceed() else (Nil, hole("op:" + opName + ":impure-receiver"))
      case ia if asIndex(ia).isDefined =>
        val (a, b) = asIndex(ia).get
        if (reevaluable(a) && reevaluable(b)) proceed() else (Nil, hole("op:" + opName + ":impure-target"))
      case _ => (Nil, hole(genericLabel))
    }
  }

  // Preserve operand values across a later operand's lifted effects. Merely
  // concatenating preludes makes `a + (a = b)` read the new a twice in JS.
  // Logical operators also have to keep the RHS prelude on its selected path.
  def pythonLogicalValues(op: String, lhs: (List[ujson.Obj], ujson.Obj),
                          rhs: (List[ujson.Obj], ujson.Obj)): (List[ujson.Obj], ujson.Obj) = {
    val (pa, ae) = lhs; val (pb, be) = rhs
    val saved = freshExprVTemp(); val result = freshExprVTemp(); val state = freshExprVTemp()
    val left = ujson.Obj("k" -> "name", "v" -> saved)
    val prefix = pa :+ ujson.Obj("k" -> "assign", "x" -> saved, "e" -> ae)
    def assign(e: ujson.Obj) = ujson.Obj("k" -> "assign", "x" -> result, "e" -> e)
    def setState(e: ujson.Value) = ujson.Obj("k" -> "assign", "x" -> state, "e" -> e)
    // 0 = untested, 1 = false, 2 = true. A short circuit reuses the answer
    // already computed for that operand, even if __bool__ mutated the object.
    val evaluated = seqOf(pb ++ List(assign(be), setState(
      be.obj.getOrElse("pythonTruthCache", ujson.Obj("k" -> "int", "v" -> 0)))))
    val skipped = seqOf(List(assign(left), setState(
      ujson.Obj("k" -> "int", "v" -> (if (op == "&&") 1 else 2)))))
    val condition = ujson.Obj("k" -> "name", "v" -> saved)
    ae.obj.get("pythonTruthCache").foreach(v => condition("pythonTruthCache") = v)
    val branch = ujson.Obj("k" -> "ifte", "c" -> condition,
      "t" -> (if (op == "&&") evaluated else skipped),
      "e" -> (if (op == "&&") skipped else evaluated))
    (prefix :+ branch, ujson.Obj("k" -> "name", "v" -> result,
      "pythonTruthCache" -> ujson.Obj("k" -> "name", "v" -> state)))
  }

  // ---- JVM boxed `==` / `!=` -------------------------------------------------------
  //
  // A boxed value spells in Core as its primitive's value, and the two JVM
  // languages give `==` on boxes the opposite meaning: Kotlin's is `equals`
  // (value equality, null-safe; Language Reference, "Equality"), Java's is
  // reference identity (JLS §15.21.3) -- equal by value only inside the box
  // cache. Java's box-against-primitive form unboxes (JLS §15.21.1/§15.21.2,
  // §5.1.8), so a null box raises `NullPointerException`, which Core spells as
  // it spells `ArithmeticException` (`javaThrowNew`). kotlin2cpg erases
  // nullability (`Int?` types as `int`), so every Kotlin numeric comparison is
  // guarded, not only the provably nullable one, as `ktEquals` does for `when`.
  private def jvmBoxWidth(t: String): Option[String] = t match {
    case "java.lang.Integer" => Some("i32")
    case "java.lang.Long" => Some("i64")
    case "java.lang.Short" => Some("i16")
    case "java.lang.Byte" => Some("i8")
    case "java.lang.Character" => Some("u16")
    case _ => None
  }

  private def jvmNullLiteral(n: AstNode): Boolean = n match {
    case l: Literal => l.code.trim == "null"
    case _ => false
  }

  // The width a JVM operand compares at: a primitive's own width, or the width
  // of the number inside a box. None for booleans, floats, `null` and the untyped.
  private def jvmValueWidth(n: AstNode): Option[String] =
    if (jvmNullLiteral(n)) None
    else numericType(n).orElse(jvmBoxWidth(bareType(staticTypeOf(n))))

  private def jvmBoxed(n: AstNode): Boolean = {
    val t = bareType(staticTypeOf(n))
    !jvmNullLiteral(n) && (jvmBoxWidth(t).isDefined ||
      Set("java.lang.Boolean", "java.lang.Float", "java.lang.Double").contains(t))
  }

  private def jvmPrimitive(n: AstNode): Boolean =
    !jvmBoxed(n) && !jvmNullLiteral(n) &&
      (numericType(n).isDefined || Set("boolean", "float", "double").contains(bareType(staticTypeOf(n))))

  /** `==`/`!=` on boxed/nullable JVM values, prelude-aware, or None to keep the
    * generic lowering. Kotlin's `===` compiles to the same call name as `==` but
    * is typed ANY where `==` is typed boolean; `callTfn` carries that from the
    * call node so referential equality does not take this path. */
  private def jvmEqualityValue(op: String, a: AstNode, b: AstNode,
                               callTfn: String): Option[(List[ujson.Obj], ujson.Obj)] = {
    if (!Set("==", "!=").contains(op) || !(javaFile || ktFile) || (ktFile && callTfn == "ANY"))
      return None
    val wA = jvmValueWidth(a); val wB = jvmValueWidth(b)
    // The shapes below read an operand more than once, so an impure one is stored
    // in a temp; so is a left operand whose read the right one's effects could
    // otherwise overtake. A pure right operand is re-read for free.
    def stored(pv: (List[ujson.Obj], ujson.Obj)): (List[ujson.Obj], ujson.Obj) = {
      val t = freshExprVTemp()
      (pv._1 :+ ktAssign(t, pv._2), ktName(t))
    }
    def operands(keepA: Boolean, keepB: Boolean) = {
      val (pa, ae) = exprV(a); val (pb, be) = exprV(b)
      val storeB = !keepB && !pureNode(b)
      val left = if (keepA || (pureNode(a) && pb.isEmpty && !storeB)) (pa, ae) else stored((pa, ae))
      (left, if (storeB) stored((pb, be)) else (pb, be))
    }
    def npe(v: ujson.Obj): ujson.Obj =
      ktIf(ktIsNull(v), ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "str", "v" -> "NullPointerException")), skip)
    if (ktFile) {
      if (jvmNullLiteral(b) && wA.isDefined) {
        val (pa, ae) = exprV(a)
        val v = ktIsNull(ae)
        Some((pa, if (op == "==") v else ktNot(v)))
      } else if (jvmNullLiteral(a) && wB.isDefined) {
        val (pb, be) = exprV(b)
        val v = ktIsNull(be)
        Some((pb, if (op == "==") v else ktNot(v)))
      } else if (wA.isDefined && wB.isDefined && !(jvmBoxed(a) && jvmBoxed(b)) &&
                 !(a.isInstanceOf[Literal] && b.isInstanceOf[Literal])) {
        // `a == b` is `a == null ? b == null : a.equals(b)`, with `equals` as
        // the typed comparison. A literal operand is provably non-null, so
        // only the other side needs a guard. A box against a box of its own
        // type is also value equality here, and the generic `==` (null-safe
        // structural) already gives exactly that.
        val litA = a.isInstanceOf[Literal]; val litB = b.isInstanceOf[Literal]
        val ((pa, ae), (pb, be)) = operands(litA, litB)
        val cmp = ktBin("num:java:" + commonInt(wA.get, wB.get) + ":==", ae, be)
        val eq = if (litA || litB) {
          val other = if (litA) be else ae
          ktBin("&&", ktNot(ktIsNull(other)), cmp)
        } else ktCond(ktIsNull(ae), ktIsNull(be), ktBin("&&", ktNot(ktIsNull(be)), cmp))
        Some((pa ++ pb, if (op == "==") eq else ktNot(eq)))
      } else None
    } else {
      val boxedA = jvmBoxed(a); val boxedB = jvmBoxed(b)
      if (boxedA && boxedB) {
        // Reference identity is not modelled, so the comparison is a named
        // hole; both operands are still evaluated, in source order.
        val ((pa, _), (pb, _)) = operands(false, false)
        Some((pa ++ pb, hole("numeric:java-box-identity")))
      } else if ((boxedA && jvmPrimitive(b)) || (boxedB && jvmPrimitive(a))) {
        // Unboxing: javac unboxes an operand as soon as it is evaluated, so a
        // null left box raises before the right operand runs, a null right box
        // after it; then the values compare, after binary numeric promotion
        // when both are integral (JLS §5.6.2), else as the generic `==` does.
        val ((pa, ae), (pb, be)) = operands(false, boxedA)
        val value = if (wA.isDefined && wB.isDefined)
          ktBin("num:java:" + commonInt(wA.get, wB.get) + ":" + op, ae, be)
        else ktBin(op, ae, be)
        Some((if (boxedA) (pa :+ npe(ae)) ++ pb else pa ++ pb :+ npe(be), value))
      } else None
    }
  }

  /** `jvmEqualityValue` where no prelude can be placed (`expr`): the value when the
    * shape needs none, else a named hole rather than the generic lowering. */
  def jvmEqualityExpr(op: String, a: AstNode, b: AstNode, callTfn: String): Option[ujson.Obj] =
    jvmEqualityValue(op, a, b, callTfn).map {
      case (Nil, v) => v
      case _ => hole("numeric:jvm-equality-prelude")
    }

  def binopValue(op: String, a: AstNode, b: AstNode,
                 callTfn: String = ""): (List[ujson.Obj], ujson.Obj) = {
    val jvm = jvmEqualityValue(op, a, b, callTfn)
    if (jvm.isDefined) return jvm.get
    val (pa, ae) = exprV(a); val (pb, be) = exprV(b)
    if (pyFile && (op == "&&" || op == "||")) pythonLogicalValues(op, (pa, ae), (pb, be))
    else if (pb.isEmpty) (pa, typedBinop(op, a, b, ae, be))
    else {
      val saved = freshExprVTemp()
      val left = ujson.Obj("k" -> "name", "v" -> saved)
      val prefix = pa :+ ujson.Obj("k" -> "assign", "x" -> saved, "e" -> ae)
      if (op == "&&" || op == "||") {
        val result = freshExprVTemp()
        def assign(e: ujson.Obj) = ujson.Obj("k" -> "assign", "x" -> result, "e" -> e)
        val evaluated = seqOf(pb :+ assign(typedBinop(op, a, b,
          ujson.Obj("k" -> "bool", "v" -> (op == "&&")), be)))
        val skipped = assign(typedBinop(op, a, b, left, ujson.Obj("k" -> "unit")))
        val branch = ujson.Obj("k" -> "ifte", "c" -> left,
          "t" -> (if (op == "&&") evaluated else skipped),
          "e" -> (if (op == "&&") skipped else evaluated))
        (prefix :+ branch, ujson.Obj("k" -> "name", "v" -> result))
      } else (prefix ++ pb, typedBinop(op, a, b, left, be))
    }
  }

  /** `expr()`'s prelude-threading counterpart (research.md §3): for a node that may
    * itself carry an assignment/increment used as a VALUE, returns the statements
    * that must run first plus the resulting value expression, in source evaluation
    * order. Every node shape that cannot itself contain such a construct -- the
    * overwhelming majority -- is the unchanged base case, `(Nil, expr(n))`. */
  /** `sliceBoundJson`, prelude-aware, for `exprV` positions. Defined HERE, next to
    * `exprV`, because a Scala script forbids a forward reference that crosses a `val`
    * (`classNames`, `modelledBases`) -- placed up with the other slice helpers it
    * failed to compile. */
  def sliceBoundV(b: AstNode): (List[ujson.Obj], ujson.Obj) =
    if (isNoneBound(b)) (Nil, ujson.Obj("k" -> "unit")) else exprV(b)

  /** Thread a list of sibling operands through `exprV` in source order, hoisting every
    * prelude and completing each non-literal operand that precedes the LAST effectful one
    * into a fresh temporary -- Python Language Reference §6.16, "Python evaluates
    * expressions from left to right", is the contract a hoisted prelude must not break. */
  def threadInOrder(ops: List[AstNode]): (List[ujson.Obj], List[ujson.Value]) = {
    threadValuesInOrder(ops.map(exprV))
  }

  def threadValuesInOrder(recur: List[(List[ujson.Obj], ujson.Value)]): (List[ujson.Obj], List[ujson.Value]) = {
    val lastEffect = recur.lastIndexWhere(_._1.nonEmpty)
    val literalKinds = Set("int", "str", "bool", "float", "unit")
    var prelude = List.empty[ujson.Obj]
    val vals = recur.zipWithIndex.map { case ((pa, ae), i) =>
      prelude = prelude ++ pa
      val isLit = ae.objOpt.flatMap(_.get("k")).exists(k => literalKinds.contains(k.str))
      if (i < lastEffect && !isLit) {
        val tmp = freshExprVTemp()
        prelude = prelude :+ ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> ae)
        ujson.Obj("k" -> "name", "v" -> tmp): ujson.Value
      } else ae: ujson.Value
    }
    (prelude, vals)
  }

  // ---- Kotlin `when` and `?:` ------------------------------------------------------
  //
  // Kotlin spec, "When expressions": the subject is evaluated once; the entries are
  // tried in order and the first whose condition holds is taken; an entry condition is
  // an expression compared with the subject by `==`, an `in`/`!in` membership test, or
  // an `is`/`!is` type test; `else` takes whatever is left. A `when` used as an
  // expression without `else` is exhaustive, and the JVM backend throws
  // `NoWhenBranchMatchedException` from the impossible default. "Elvis operator
  // expressions": `a ?: b` evaluates `a`; if it is not null that is the value, and only
  // otherwise is `b` evaluated.
  //
  // What kotlin2cpg gives for them:
  //   * `when (s) { ... }` in expression position is a call `<operator>.when`. Its first
  //     argument is a BLOCK holding the subject (or `val y = e`); each further argument
  //     is a BLOCK per entry: the condition expressions, then the body as the LAST child.
  //     The condition KINDS are not kept: `is T` leaves no node at all, `in e` leaves an
  //     UNKNOWN node `in` before `e`, and `else` leaves nothing -- so `1, is String -> a`
  //     and `1 -> a` are the same tree. Each entry's source text (from the BLOCK's
  //     line/column) is therefore read back, and must agree with the tree condition for
  //     condition, or the entry is the named hole `op:when:branch-unread`.
  //   * `when (s) { ... }` in statement position is a SWITCH whose body holds one
  //     JUMP_TARGET per entry, with the entry's text as its code, and NO condition nodes.
  //     `ktWhenStmt` reads literal conditions from that text; others are named holes.
  //     (Before this, the generic switch lowering consumed those JUMP_TARGETs with no
  //     value, so no entry ever matched and every such `when` was silently skipped.)
  //   * a `when` without a subject is already nested `<operator>.conditional`.
  //   * `a ?: b` is `<operator>.elvis(a, b)`; `b` may be `return`, `throw`, `break` or
  //     `continue` (type `Nothing`). `?.` is spelled exactly like `.`, so a safe call is
  //     recognised from its own code (`ktSafeReceiver`).
  // Conditions Core cannot decide faithfully stay named holes, at the entry they belong
  // to: `op:when:is-type-test` (a type `ktTypeTest` classifies but Core cannot test),
  // `op:when:is:unknown-type` (a type it cannot classify: a type parameter, a platform
  // or generic type), `op:when:in-non-range`, `op:when:equality-type` (Kotlin `==` is
  // `equals`; only the types whose `equals` Core has are compared), `op:when:guard`,
  // `op:when:stmt-label-unread`.

  def ktFile: Boolean = { val f = currentFile.toLowerCase; f.endsWith(".kt") || f.endsWith(".kts") }

  private def ktName(v: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> v)
  private def ktAssign(x: String, e: ujson.Value): ujson.Obj = ujson.Obj("k" -> "assign", "x" -> x, "e" -> e)
  private def ktUnit: ujson.Obj = ujson.Obj("k" -> "unit")
  private def ktIsNull(e: ujson.Value): ujson.Obj = ujson.Obj("k" -> "binop", "op" -> "==", "a" -> e, "b" -> ktUnit)
  private def ktNot(e: ujson.Value): ujson.Obj = ujson.Obj("k" -> "unop", "op" -> "!", "a" -> e)
  private def ktBin(op: String, a: ujson.Value, b: ujson.Value): ujson.Obj =
    ujson.Obj("k" -> "binop", "op" -> op, "a" -> a, "b" -> b)
  private def ktIf(c: ujson.Value, t: ujson.Obj, e: ujson.Obj): ujson.Obj =
    ujson.Obj("k" -> "ifte", "c" -> c, "t" -> t, "e" -> e)
  private def ktCond(c: ujson.Value, t: ujson.Value, e: ujson.Value): ujson.Obj =
    ujson.Obj("k" -> "cond", "c" -> c, "t" -> t, "e" -> e)
  private def ktSorted(n: AstNode): List[AstNode] = kidsOf(n).sortBy(_.order)

  // ---- Kotlin enum entries -------------------------------------------------------
  //
  // The model's one spelling of an enum entry is the function value `fnref "<E>$<X>"`:
  // kotlin2cpg gives a bare `X` inside the enum as a TYPE_REF to `<E>$<X>`, which the
  // export already reads that way, and the JVM oracle encodes an entry the same way
  // (scripts/differential.py, `Val.fn "<enum>$<ENTRY>"`). The qualified `E.X` is a
  // different tree -- `<operator>.fieldAccess(TYPE_REF E, FIELD_IDENTIFIER X)` -- and
  // was read as a field of the function value `E`, which has none (`field:X:non-object`
  // at run time, `op:when:enum-entry` as a `when` condition). It now denotes the same
  // value. Kotlin's `==` on an enum is `Enum.equals`, which is final and is identity, and
  // two entries are the same object exactly when their names are equal, so Core's `==` on
  // the two `Val.fn` spellings (equal names) is that `equals`; `null == E.X` is false.
  //
  // Only enums declared in the analysed code are known: an enum class whose declaration
  // reads `enum class <Name>` and whose entry `X` has its own TYPE_DECL `<E>$<X>` (the one
  // kotlin2cpg emits per entry). An entry of a dependency's enum reaches here as an
  // IDENTIFIER receiver with no declaration, and stays the hole it was.

  /** Enum classes of the analysed Kotlin code: full name -> entry names. */
  lazy val ktEnumEntries: Map[String, Set[String]] = {
    val decls = cpg.typeDecl.isExternal(false).l
    val names = decls.map(_.fullName).toSet
    decls.filter { td =>
      val f = td.filename.toLowerCase
      (f.endsWith(".kt") || f.endsWith(".kts")) && td.lineNumber.isDefined && {
        val simple = td.name.split('$').last.split('.').last
        val header = typeDeclSourceWindow(td).take(2000).takeWhile(_ != '{')
        ("\\benum\\s+class\\s+" + java.util.regex.Pattern.quote(simple) + "\\b").r
          .findFirstIn(header).isDefined
      }
    }.map { td =>
      td.fullName -> td.member.name.l.filter(m => names.contains(td.fullName + "$" + m)).toSet
    }.filter(_._2.nonEmpty).toMap
  }

  /** The types the analysed Kotlin code declares, except an enum's entries (they have
    * their own TYPE_DECLs; the enum class itself is in). kotlin2cpg also emits a
    * TYPE_DECL per function (`s.f:boolean(java.lang.Object)`) and one `<global>` per
    * file (`Is.kt:Is.kt:s`), whose names carry `(` or `:`; a type's name carries
    * neither. */
  lazy val ktAnalysedTypes: Set[String] = {
    val entries = ktEnumEntries.toSeq.flatMap { case (e, xs) => xs.map(x => e + "$" + x) }.toSet
    cpg.typeDecl.isExternal(false).l
      .filter { td =>
        val f = td.filename.toLowerCase
        (f.endsWith(".kt") || f.endsWith(".kts")) && td.lineNumber.isDefined &&
          !td.fullName.contains("(") && !td.fullName.contains(":")
      }
      .map(_.fullName).toSet -- entries
  }

  /** `(package, explicit imports by the name they bind, star-imported packages)` of a
    * Kotlin file, read from its header text. */
  def ktImportScope(file: String): (String, Map[String, String], List[String]) = {
    val pkgRe = "\\s*package\\s+([\\w.`]+).*".r
    val impRe = "\\s*import\\s+([\\w.`]+?)(\\.\\*)?(?:\\s+as\\s+(\\w+))?\\s*;?\\s*(//.*)?".r
    var pkg = ""
    val explicit = collection.mutable.Map.empty[String, String]
    val stars = collection.mutable.ListBuffer.empty[String]
    fileLines(file).foreach {
      case pkgRe(p) => pkg = p.replace("`", "")
      case impRe(p, star, as, _) =>
        val q = p.replace("`", "")
        if (star != null) stars += q
        else explicit(Option(as).getOrElse(q.split('.').last)) = q
      case _ =>
    }
    (pkg, explicit.toMap, stars.toList)
  }

  /** `<E>$<X>` when `n` is the qualified entry `E.X` of an analysed enum (`ktEnumEntries`),
    * or the bare `X` kotlin2cpg resolves to the entry's own type. */
  def ktEnumEntryOf(n: AstNode): Option[String] = n match {
    case c: Call if ktFile && fieldOps.contains(callName(c)) => ktSorted(c) match {
      case (t: TypeRef) :: (f: FieldIdentifier) :: Nil
          if ktEnumEntries.get(t.typeFullName).exists(_.contains(f.canonicalName)) &&
             (c.typeFullName.isEmpty || c.typeFullName == "ANY" || c.typeFullName == t.typeFullName) =>
        Some(t.typeFullName + "$" + f.canonicalName)
      case _ => None
    }
    case t: TypeRef if ktFile && t.typeFullName.contains("$") =>
      val (e, x) = (t.typeFullName.substring(0, t.typeFullName.lastIndexOf('$')),
                    t.typeFullName.substring(t.typeFullName.lastIndexOf('$') + 1))
      if (ktEnumEntries.get(e).exists(_.contains(x))) Some(t.typeFullName) else None
    case _ => None
  }

  /** The entry a `when` condition's TEXT names, for a subject of the analysed enum
    * `enumType`: `Q.X` where `Q` spells the enum (its simple name, or a dotted suffix of
    * its full name: `Outer.Mode`, `p.Outer.Mode`) and `X` is one of its entries. A bare
    * `X` is not read: it may be a constant of the enum's type that is not the entry. */
  def ktEnumEntryText(enumType: String, text: String): Option[String] =
    ktEnumEntries.get(enumType).flatMap { entries =>
      val t = text.filterNot(_.isWhitespace)
      val dot = t.lastIndexOf('.')
      if (dot <= 0) None
      else {
        val (q, x) = (t.substring(0, dot), t.substring(dot + 1))
        val dotted = enumType.replace('$', '.')
        if (entries.contains(x) && (dotted == q || dotted.endsWith("." + q))) Some(enumType + "$" + x)
        else None
      }
    }

  /** The conditions of one `when` entry, from its source text: everything up to the
    * entry's top-level `->`, split at top-level commas, comments removed, trimmed.
    * Strings (escapes, `${}` templates, raw `"""` strings), character literals,
    * backquoted names and comments (nested, as Kotlin has them) are skipped; `( [ {`
    * nest. `None` when the text ends, or a bracket closes, before an `->`. */
  def ktConditionsAt(text: String): Option[List[String]] = {
    val n = text.length
    def skipQuoted(i0: Int, q: Char): Int = {
      var i = i0 + 1
      while (i < n && text.charAt(i) != q && text.charAt(i) != '\n') {
        if (text.charAt(i) == '\\') i += 1
        i += 1
      }
      if (i < n && text.charAt(i) == q) i + 1 else -1
    }
    def skipComment(i0: Int): Int =
      if (text.startsWith("//", i0)) { val e = text.indexOf('\n', i0); if (e < 0) n else e }
      else {
        var depth = 0
        var i = i0
        var end = -1
        while (end < 0 && i < n) {
          if (text.startsWith("/*", i)) { depth += 1; i += 2 }
          else if (text.startsWith("*/", i)) { depth -= 1; i += 2; if (depth == 0) end = i }
          else i += 1
        }
        end
      }
    def skipString(i0: Int): Int = {
      val raw = text.startsWith("\"\"\"", i0)
      var i = i0 + (if (raw) 3 else 1)
      var end = -1
      while (end < 0 && i >= 0 && i < n) {
        if (raw && text.startsWith("\"\"\"", i)) {
          var j = i + 3
          while (j < n && text.charAt(j) == '"') j += 1
          end = j
        } else if (!raw && text.charAt(i) == '"') end = i + 1
        else if (!raw && text.charAt(i) == '\n') i = -1
        else if (!raw && text.charAt(i) == '\\') i += 2
        else if (text.startsWith("${", i)) i = skipCode(i + 2)
        else i += 1
      }
      end
    }
    // Code up to and including the `}` closing a `${`; the index after it, or -1.
    def skipCode(i0: Int): Int = {
      var i = i0
      var depth = 0
      var end = -1
      while (end < 0 && i >= 0 && i < n) {
        val ch = text.charAt(i)
        if (ch == '"') i = skipString(i)
        else if (ch == '\'' || ch == '`') i = skipQuoted(i, ch)
        else if (text.startsWith("//", i) || text.startsWith("/*", i)) i = skipComment(i)
        else if (ch == '(' || ch == '[' || ch == '{') { depth += 1; i += 1 }
        else if (ch == ')' || ch == ']' || ch == '}') {
          if (depth == 0) { if (ch == '}') end = i + 1 else i = -1 }
          else { depth -= 1; i += 1 }
        } else i += 1
      }
      end
    }
    val parts = scala.collection.mutable.ListBuffer.empty[String]
    val cur = new StringBuilder
    var i = 0
    var depth = 0
    var result: Option[List[String]] = None
    var failed = false
    while (result.isEmpty && !failed && i < n) {
      val ch = text.charAt(i)
      def take(j: Int): Unit = if (j < 0) failed = true else { cur ++= text.substring(i, j); i = j }
      if (ch == '"') take(skipString(i))
      else if (ch == '\'' || ch == '`') take(skipQuoted(i, ch))
      else if (text.startsWith("//", i) || text.startsWith("/*", i)) {
        val j = skipComment(i)
        if (j < 0) failed = true else { cur += ' '; i = j }
      }
      else if (ch == '(' || ch == '[' || ch == '{') { depth += 1; cur += ch; i += 1 }
      else if (ch == ')' || ch == ']' || ch == '}') {
        if (depth == 0) failed = true else { depth -= 1; cur += ch; i += 1 }
      }
      else if (depth == 0 && ch == ',') { parts += cur.toString.trim; cur.clear(); i += 1 }
      else if (depth == 0 && text.startsWith("->", i)) {
        // Kotlin allows a trailing comma after the last condition (`A, B, ->`).
        val last = cur.toString.trim
        if (last.nonEmpty || parts.isEmpty) parts += last
        if (parts.exists(_.isEmpty)) failed = true else result = Some(parts.toList)
      }
      else { cur += ch; i += 1 }
    }
    result
  }

  /** `else`, `is`, `in`, `!in`, `guard` or `expr` for one condition's text. */
  def ktConditionKind(t: String): String = {
    def word(w: String) = t.startsWith(w) &&
      (t.length == w.length || !(t.charAt(w.length).isLetterOrDigit || t.charAt(w.length) == '_'))
    if (t == "else") "else"
    else if ("\\bif\\b".r.findFirstIn(t).isDefined) "guard"
    else if (word("is") || word("!is")) "is"
    else if (word("in")) "in"
    else if (word("!in")) "!in"
    else "expr"
  }

  /** Does the CPG node's code spell the same condition as the source text? Whitespace
    * is ignored, and so are parentheses around the whole text. */
  def ktSameText(text: String, node: AstNode): Boolean = {
    def norm(s: String) = s.filterNot(_.isWhitespace)
    var t = norm(text)
    val c = norm(node.code)
    while (t != c && t.startsWith("(") && t.endsWith(")")) t = t.drop(1).dropRight(1)
    t == c
  }

  /** One entry's conditions, each its kind, its text and (except `is`/`else`) its CPG
    * node. A reading that does not match the tree node for node is a `Left`. */
  def ktEntryConditions(entry: AstNode, condNodes: List[AstNode]): Either[String, List[(String, String, Option[AstNode])]] = {
    val lines = fileLines(currentFile)
    val texts = (entry.lineNumber.map(_.intValue), entry.columnNumber.map(_.intValue)) match {
      case (Some(l), Some(c)) if l >= 1 && l <= lines.size && c >= 0 && c <= lines(l - 1).length =>
        ktConditionsAt((lines(l - 1).drop(c) :: lines.drop(l).take(400)).mkString("\n"))
      case _ => None
    }
    texts match {
      case None => Left("op:when:branch-unread")
      case Some(ts) =>
        val kinds = ts.map(ktConditionKind)
        if (kinds.contains("guard")) Left("op:when:guard")
        else if (kinds.contains("else"))
          (if (ts.size == 1 && condNodes.isEmpty) Right(List(("else", "", None))) else Left("op:when:branch-unread"))
        else {
          var rest = condNodes
          var bad = false
          val out = ts.zip(kinds).map { case (t, k) =>
            k match {
              case "is" => (k, t, None)
              case "in" | "!in" =>
                rest match {
                  case (u: Unknown) :: (e: AstNode) :: more if u.code.trim == k && !e.isInstanceOf[Unknown] &&
                      ktSameText(t.drop(k.length), e) =>
                    rest = more; (k, t, Some(e))
                  case _ => bad = true; (k, t, None)
                }
              case _ =>
                rest match {
                  case (e: AstNode) :: more if !e.isInstanceOf[Unknown] && ktSameText(t, e) =>
                    rest = more; (k, t, Some(e))
                  case _ => bad = true; (k, t, None)
                }
            }
          }
          if (bad || rest.nonEmpty) Left("op:when:branch-unread") else Right(out)
        }
    }
  }

  /** Kotlin `subject == v`, for the types whose `equals` Core has: integers and
    * characters (typed `==`), booleans, a string literal (`String.equals`, which is
    * false against `null`), and `null` itself. Anything else (a data class, a
    * collection, an enum entry...) is `op:when:equality-type`: Core's `==` there is
    * reference or structural equality, not the class's `equals`. */
  def ktEquals(subjNode: AstNode, subj: ujson.Obj, v: AstNode): Either[String, (List[ujson.Obj], ujson.Obj)] = {
    val boolTy = Set("boolean", "java.lang.Boolean")
    v match {
      case l: Literal if l.code.trim == "null" => Right((Nil, ktIsNull(subj)))
      case l: Literal if l.code.trim.startsWith("\"") =>
        val lv = expr(l)
        if (lv("k").str != "str") Left("op:when:equality-type")
        else Right((Nil, ujson.Obj("k" -> "mcall", "recv" -> lv, "m" -> "equals", "args" -> ujson.Arr(subj))))
      // kotlin2cpg may give `Long?` the primitive's name, so the subject can still be
      // null here: Kotlin's `null == 1L` is false, which the guard says.
      case _ if numericType(subjNode).isDefined && numericType(v).isDefined =>
        val (p, ve) = exprV(v)
        Right((p, ktBin("&&", ktNot(ktIsNull(subj)), typedBinop("==", subjNode, v, subj, ve))))
      // An integer or character LITERAL against a subject whose type the CPG does not
      // give as a primitive (`Long?`, or unresolved): Kotlin's type check only admits a
      // subject of an integer (resp. `Char`) type or its nullable form here, so the
      // subject is null or an integer within its own range, and exact comparison at the
      // widest width is its `==`.
      case _ if ktIntLiteral(v).isDefined =>
        Right((Nil, ktBin("&&", ktNot(ktIsNull(subj)), ktBin("num:java:i64:==", subj, intLit(ktIntLiteral(v).get)))))
      case l: Literal if l.code.trim == "true" || l.code.trim == "false" =>
        Right((Nil, ktBin("==", subj, expr(l))))
      case _ if boolTy.contains(bareType(staticTypeOf(subjNode))) && bareType(staticTypeOf(v)) == "boolean" =>
        val (p, ve) = exprV(v)
        Right((p, ktBin("==", subj, ve)))
      // An entry of an analysed enum (`ktEnumEntryOf`): `Enum.equals` is identity, and
      // identity of two entries is equality of their `Val.fn` names.
      case _ if ktEnumEntryOf(v).isDefined =>
        Right((Nil, ktBin("==", subj, typeValue(ktEnumEntryOf(v).get))))
      // `Type.ENTRY` of any other type: an entry of a dependency's enum (it arrives with
      // an IDENTIFIER receiver) or another static member, whose `equals` Core does not
      // know, so it is named rather than compared.
      case c: Call if fieldOps.contains(callName(c)) && ktSorted(c).headOption.exists {
            case _: TypeRef => true
            case i: Identifier => i.name.headOption.exists(_.isUpper)
            case _ => false
          } =>
        Left("op:when:enum-entry")
      case _ => Left("op:when:equality-type")
    }
  }

  /** The value of an integer or character literal, or of `-` applied to one. */
  def ktIntLiteral(v: AstNode): Option[BigInt] = v match {
    case l: Literal if numericType(l).isDefined =>
      expr(l) match {
        case o if o("k").str == "int" => scala.util.Try(BigInt(o("v") match {
          case ujson.Str(s) => s
          case ujson.Num(d) => d.toLong.toString
          case other => other.toString
        })).toOption
        case _ => None
      }
    case c: Call if callName(c) == "<operator>.minus" && kidsOf(c).size == 1 =>
      ktIntLiteral(kidsOf(c).head).map(-_)
    case _ => None
  }

  /** `(!is, the written type)` of one `is`/`!is` condition's text: `is Mode`, `!is Int`. */
  def ktIsText(text: String): (Boolean, String) = {
    val neg = text.startsWith("!is")
    (neg, text.drop(if (neg) 3 else 2).trim)
  }

  /** The Core test for Kotlin `subj is T`, negated for `!is T`. `jvm` is the TYP_REF's
    * `typeFullName` when the CPG holds one (a plain expression), `spelling` the written
    * type otherwise (a `when` entry, or a TYP_REF kotlin2cpg left `ANY`); kotlin2cpg erases `?` from every CPG type name,
    * so nullability is read from the spelling, and only the target's matters (a `T?`
    * target admits null as well). Three tests are faithful in Core: a subject whose
    * static type already is the target holds null or the target, so the test is a null
    * check (`true` for a `T?` target, which admits null too); `Any`/`Object` is every
    * non-null value (`true` for `Any?`); an analysed enum is final, so its values are
    * exactly its entries and the test is their disjunction (`null` too for `T?`). A
    * type the JVM names but Core has no `.java`-dialect test op for -- the Kotlin value
    * types (`Int` and `Long` share the width-free `.int`, where the JVM's `1L is Int`
    * is false), an analysed class (a `.ref` carries its class, but not the hierarchy an
    * `open`/`sealed`/interface `T` needs) -- is `typeLabel`. A subject whose value is
    * not pure is refused that disjunction (`op:is:value-position`): it would re-read
    * the subject once per entry, and a plain expression has no prelude for a temporary.
    * A type the CPG only erases to `Object` (a type parameter) or spells without a
    * declaration here (a platform type) is `unknownLabel`. */
  def ktTypeTest(subjNode: AstNode, subj: ujson.Obj, subjPure: Boolean, negated: Boolean,
                 jvm: Option[String], spelling: String,
                 typeLabel: String, unknownLabel: String): Either[String, ujson.Obj] = {
    val trueLit = ujson.Obj("k" -> "bool", "v" -> true)
    def test(t: ujson.Obj) = Right(if (negated) ktNot(t) else t)
    val subjT = bareType(staticTypeOf(subjNode)).stripSuffix("?")
    val nullable = spelling.endsWith("?")
    val name = spelling.stripSuffix("?").trim
    val builtin = Map("String" -> "java.lang.String", "Int" -> "int", "Long" -> "long",
                      "Boolean" -> "boolean", "Char" -> "char", "Short" -> "short",
                      "Byte" -> "byte", "Double" -> "double", "Float" -> "float")
    // A written simple name resolves as Kotlin resolves it (Kotlin spec, "Linked
    // scopes"): an explicit import, then the file's own package, then star imports, then
    // the default imports. Only the analysed types are known in the middle two, so a
    // default-imported name is read only when no star import can shadow it: none, or
    // only the standard library's own packages, which declare no type of these names.
    // (`ktAnalysedTypes` by suffix matched any package's `T`, an imported namesake too.)
    val target = jvm.filter(t => t.nonEmpty && t != "ANY").orElse {
      val (pkg, explicit, stars) = ktImportScope(currentFile)
      def analysedIn(p: String) = Some(if (p.isEmpty) name else p + "." + name).filter(ktAnalysedTypes)
      val starred = stars.flatMap(analysedIn)
      val stdStars = stars.forall(p => Seq("kotlin", "java", "javax").exists(s => p == s || p.startsWith(s + ".")))
      if (name.contains('.')) Some(name)
      else explicit.get(name)
        .orElse(analysedIn(pkg))
        .orElse(starred match { case List(t) => Some(t); case _ => None })
        .orElse(if (starred.nonEmpty || !stdStars) None
                else builtin.get(name).orElse(
                  if (name == "Any" || name == "Object") Some("java.lang.Object") else None))
    }
    target match {
      case Some("java.lang.Object") =>
        // Not `Any`/`Object` itself: the CPG erased something else to `Object` -- a
        // type parameter -- and there is no type to test.
        if (name == "Any" || name == "Object")
          test(if (nullable) trueLit else ktNot(ktIsNull(subj)))
        else Left(unknownLabel)
      case Some(t) if t == subjT && subjT.nonEmpty && subjT != "ANY" =>
        test(if (nullable) trueLit else ktNot(ktIsNull(subj)))
      case Some(t) if ktEnumEntries.contains(t) =>
        if (!subjPure) Left("op:is:value-position")
        else {
          val eqs = ktEnumEntries(t).toList.sorted.map(x => ktBin("==", subj, typeValue(t + "$" + x)))
          test((if (nullable) ktIsNull(subj) :: eqs else eqs).reduceLeft((a, b) => ktBin("||", a, b)))
        }
      case Some(t) if builtin.values.toSet(t) || ktAnalysedTypes.contains(t) => Left(typeLabel)
      case _ => Left(unknownLabel)
    }
  }

  /** The test of one condition against the subject. */
  def ktSubjectTest(subjNode: AstNode, subj: ujson.Obj, kind: String, text: String,
                    v: Option[AstNode]): Either[String, (List[ujson.Obj], ujson.Obj)] = kind match {
    case "is" =>
      val (neg, spelling) = ktIsText(text)
      ktTypeTest(subjNode, subj, true, neg, None, spelling,
                 "op:when:is-type-test", "op:when:is:unknown-type").map(e => (Nil, e))
    case "in" | "!in" => v match {
      // `lo..hi` and `lo until hi` over integers or characters, with pure bounds: the
      // range is built when the entry is tried, so re-reading pure bounds is the same.
      case Some(r: Call) if (callName(r) == "<operator>.range" ||
                             r.methodFullName.startsWith("kotlin.ranges.until:")) &&
          ktSorted(r).size == 2 && ktSorted(r).forall(pureNode) &&
          numericType(subjNode).isDefined && ktSorted(r).forall(k => numericType(k).isDefined) =>
        val List(lo, hi) = ktSorted(r)
        val upper = if (callName(r) == "<operator>.range") "<=" else "<"
        val t = ktBin("&&", ktNot(ktIsNull(subj)),
                      ktBin("&&", typedBinop("<=", lo, subjNode, expr(lo), subj),
                                  typedBinop(upper, subjNode, hi, subj, expr(hi))))
        Right((Nil, if (kind == "!in") ktNot(t) else t))
      // Literal bounds against a subject the CPG gives no primitive type: as for a
      // literal entry in `ktEquals`, the subject is then an integer of its own range.
      case Some(r: Call) if (callName(r) == "<operator>.range" ||
                             r.methodFullName.startsWith("kotlin.ranges.until:")) &&
          ktSorted(r).size == 2 && ktSorted(r).forall(k => ktIntLiteral(k).isDefined) =>
        val List(lo, hi) = ktSorted(r).map(k => intLit(ktIntLiteral(k).get))
        val upper = if (callName(r) == "<operator>.range") "num:java:i64:<=" else "num:java:i64:<"
        val t = ktBin("&&", ktNot(ktIsNull(subj)),
                      ktBin("&&", ktBin("num:java:i64:<=", lo, subj), ktBin(upper, subj, hi)))
        Right((Nil, if (kind == "!in") ktNot(t) else t))
      case _ => Left("op:when:in-non-range")
    }
    case _ => ktEquals(subjNode, subj, v.get)
  }

  def ktIsJump(n: AstNode): Boolean = n match {
    case _: Return => true
    case cs: ControlStructure => Set("THROW", "BREAK", "CONTINUE").contains(cs.controlStructureType)
    case _ => false
  }

  /** A `when` body or the right side of `?:`: its prelude and its value, or no value
    * when it is a jump (`return`, `throw`, `break`, `continue`: Kotlin's `Nothing`), which
    * leaves before any value is needed. A block's value is its last expression; an
    * assignment there is a statement, and the block's value is `Unit`. */
  def ktBranchV(n: AstNode): (List[ujson.Obj], Option[ujson.Obj]) = n match {
    case j if ktIsJump(j) => (List(stmt(j)), None)
    case b: Block if ctorAlloc(kidsOf(b)).isDefined =>
      val (p, v) = valueOf(b)
      (p, Some(v))
    case b: Block =>
      kidsOf(b).filterNot(_.isInstanceOf[Local]) match {
        case Nil => (Nil, Some(ktUnit))
        case ks =>
          val (p, v) = ktBranchV(ks.last)
          (stmts(ks.init) ++ p, v)
      }
    case c: Call if callName(c) == "<operator>.assignment" || augOps.contains(callName(c)) =>
      (List(stmt(c)), Some(ktUnit))
    case other =>
      val (p, v) = exprV(other)
      (p, Some(v))
  }

  /** `Right(Some(r))` when `n` is a member access through `?.` with receiver `r`,
    * `Right(None)` when it is not one, `Left` when its code cannot be read. kotlin2cpg
    * spells `r?.f` and `r?.m()` exactly as `r.f` and `r.m()`; what follows the
    * receiver's own text in the node's code is the only record of the operator. A
    * property of the implicit receiver (`v?.length` in a class with `val v`) has the
    * receiver `this.v`, whose code is not a prefix of the node's: its own field name is. */
  def ktSafeReceiver(n: AstNode): Either[String, Option[AstNode]] = n match {
    case c: Call if fieldOps.contains(callName(c)) || !callName(c).startsWith("<operator>") =>
      val recv =
        if (fieldOps.contains(callName(c))) ktSorted(c).headOption
        else ktSorted(c).find(aidx(_) == 0).orElse(ktSorted(c).find(aidx(_) == 1))
      def norm(s: String) = s.filterNot(_.isWhitespace)
      val code = norm(c.code)
      if (!fieldOps.contains(callName(c)) && code.startsWith(norm(c.name) + "(")) Right(None)
      else recv match {
        case Some(r) =>
          val rc = norm(r.code)
          val implicitThis = r match {
            case f: Call if fieldOps.contains(callName(f)) && rc.startsWith("this.") =>
              asField(f).collect { case (_: Identifier, name) if rc == "this." + name => name }
            case _ => None
          }
          if (rc.nonEmpty && (code.startsWith(rc + "?.") || code.startsWith("(" + rc + ")?."))) Right(Some(r))
          else if (rc.nonEmpty && (code.startsWith(rc) || code.startsWith("(" + rc + ")"))) Right(None)
          else if (implicitThis.exists(f => code.startsWith(f + "?."))) Right(Some(r))
          else if (implicitThis.exists(f => code.startsWith(f + "."))) Right(None)
          else if (ktTopLevelSafe(c.code)) Left("op:elvis:safe-call-unread")
          else Right(None)
        case None => if (ktTopLevelSafe(c.code)) Left("op:elvis:safe-call-unread") else Right(None)
      }
    case _ => Right(None)
  }

  /** Does `code` contain `?.` outside every bracket, string and comment? One that occurs
    * only inside an argument list or a lambda (`runCatching { a?.b }`, `f(x?.y)`) belongs
    * to a nested node, not to this one. */
  def ktTopLevelSafe(code: String): Boolean = {
    val n = code.length
    var i = 0
    var depth = 0
    var found = false
    while (!found && i < n) {
      val ch = code.charAt(i)
      if (ch == '"') {
        // A string, raw or not, with `${...}` templates: skipped whole.
        val raw = code.startsWith("\"\"\"", i)
        i += (if (raw) 3 else 1)
        var tpl = 0
        var done = false
        while (!done && i < n) {
          if (tpl == 0 && raw && code.startsWith("\"\"\"", i)) { i += 3; done = true }
          else if (tpl == 0 && !raw && code.charAt(i) == '"') { i += 1; done = true }
          else if (tpl == 0 && !raw && code.charAt(i) == '\\') i += 2
          else if (code.startsWith("${", i)) { tpl += 1; i += 2 }
          else if (tpl > 0 && code.charAt(i) == '{') { tpl += 1; i += 1 }
          else if (tpl > 0 && code.charAt(i) == '}') { tpl -= 1; i += 1 }
          else i += 1
        }
      } else if (ch == '\'') {
        i += 1
        while (i < n && code.charAt(i) != '\'') i += (if (code.charAt(i) == '\\') 2 else 1)
        i += 1
      } else if (code.startsWith("//", i)) {
        val e = code.indexOf('\n', i); i = if (e < 0) n else e
      } else if (code.startsWith("/*", i)) {
        val e = code.indexOf("*/", i + 2); i = if (e < 0) n else e + 2
      } else if (ch == '(' || ch == '[' || ch == '{') { depth += 1; i += 1 }
      else if (ch == ')' || ch == ']' || ch == '}') { depth = (depth - 1).max(0); i += 1 }
      else if (depth == 0 && code.startsWith("?.", i)) found = true
      else i += 1
    }
    found
  }

  // ---- Kotlin properties and extensions of String and the collections ----------------
  //
  // `s.length` and `xs.size` are PROPERTIES in Kotlin, a fieldAccess in the CPG, and were
  // read as fields of a value with none (`field:length:non-object`). Kotlin compiles them
  // to `String.length()` / `Collection.size()` / `Map.size()` (Kotlin spec, "Mapped
  // types": `kotlin.String` is `java.lang.String`, `kotlin.collections.List` is
  // `java.util.List`), which is what `mcall` reaches on a `.str` / `.list` / `.dict`
  // (`Stdlib.javaStringMethod`: UTF-16 code units, a hole outside the BMP). Only a
  // receiver whose static type is one of those types is read this way; a property of
  // any other class stays a field. `isEmpty()` / `isNotEmpty()` on a `CharSequence`,
  // `Collection` or `Map` are standard-library EXTENSIONS (`kotlin.text.isEmpty`, ...),
  // defined as `length == 0` / `!isEmpty()`, and are lowered to that.

  private val ktStringTypes = Set("java.lang.String", "java.lang.CharSequence", "kotlin.String",
                                  "kotlin.CharSequence")
  private val ktCollectionTypes = Set(
    "java.util.List", "java.util.ArrayList", "java.util.LinkedList", "java.util.Collection",
    "java.util.Set", "java.util.HashSet", "java.util.LinkedHashSet", "java.util.SortedSet",
    "java.util.TreeSet", "java.util.Map", "java.util.HashMap", "java.util.LinkedHashMap",
    "java.util.SortedMap", "java.util.TreeMap",
    "kotlin.collections.List", "kotlin.collections.MutableList", "kotlin.collections.Collection",
    "kotlin.collections.MutableCollection", "kotlin.collections.Set", "kotlin.collections.MutableSet",
    "kotlin.collections.Map", "kotlin.collections.MutableMap", "kotlin.collections.ArrayList",
    "kotlin.collections.HashMap", "kotlin.collections.LinkedHashMap", "kotlin.collections.HashSet",
    "kotlin.collections.LinkedHashSet")

  private def ktReceiverType(n: AstNode): String = {
    val t = bareType(staticTypeOf(n)).stripSuffix("?")
    if (t.contains("<")) t.substring(0, t.indexOf('<')) else t
  }

  /** `length` / `size` for `s.length` / `xs.size` on a String / collection receiver. */
  def ktPropertyMethod(c: Call): Option[String] = ktSorted(c) match {
    case recv :: (f: FieldIdentifier) :: Nil =>
      val t = ktReceiverType(recv)
      f.canonicalName match {
        case "length" if ktStringTypes.contains(t) => Some("length")
        case "size" if ktCollectionTypes.contains(t) => Some("size")
        case _ => None
      }
    case _ => None
  }

  /** `kotlin.text.isEmpty(s)`, `kotlin.text.isNotEmpty(s)`, `kotlin.collections.isNotEmpty(xs)`
    * (static extension calls, the receiver at argument index 1). */
  def ktStdlibCall(c: Call): Option[ujson.Obj] = {
    val recv = ktSorted(c).filter(aidx(_) == 1)
    val m = c.methodFullName
    val isExt = c.dispatchType == "STATIC_DISPATCH" && recv.size == 1 && kidsOf(c).size == 1 &&
      (m.startsWith("kotlin.text.") || m.startsWith("kotlin.collections."))
    if (!isExt) None
    else {
      val t = ktReceiverType(recv.head)
      val known = ktStringTypes.contains(t) || ktCollectionTypes.contains(t)
      def isEmpty = ujson.Obj("k" -> "mcall", "recv" -> expr(recv.head), "m" -> "isEmpty", "args" -> ujson.Arr())
      m.takeWhile(_ != ':') match {
        case "kotlin.text.isEmpty" | "kotlin.collections.isEmpty" if known => Some(isEmpty)
        case "kotlin.text.isNotEmpty" | "kotlin.collections.isNotEmpty" if known => Some(ktNot(isEmpty))
        case _ => None
      }
    }
  }

  // ---- Kotlin `?.` in any position -------------------------------------------------
  //
  // Kotlin spec, "Navigation operators": `r?.m(args)` / `r?.f` evaluates `r` once; when
  // it is null the whole expression is null and neither the member nor the arguments are
  // evaluated, otherwise it is `r.m(args)` / `r.f` on that value. The export used to read
  // `?.` as `.` everywhere except the left of `?:` -- a member of `null` evaluated
  // anyway: a hole for a field or method, and for a call that takes the receiver as its
  // first argument (an extension function) a run of that function on `null`.
  //
  // With a prelude (`ktSafeCallV`), `r` is evaluated into a temporary, and the member
  // access is lowered with `r`'s value READ FROM that temporary (`ktReceiverTemp`, which
  // `expr`/`exprV`/`valueOf` consult before anything else): one evaluation, however `r`
  // is shaped. The lowering must actually read the temporary -- one that rebuilt `r`
  // from the tree, or dropped it, would evaluate `r` twice or not at all -- so a result
  // that does not mention it is the hole `op:safe-call:receiver-unread`. Without a
  // prelude (`ktSafeCallPure`) only a re-readable receiver is guarded (it is read for the
  // test and again for the member); any other is `op:safe-call:value-position`.

  /** Node ids whose `?.` is being lowered right now, so the member access is not taken
    * for a safe call again. */
  val ktSafeActive = collection.mutable.Set.empty[Long]
  /** Receiver node id -> the temporary that holds its value. */
  val ktReceiverTemp = collection.mutable.Map.empty[Long, ujson.Obj]

  def ktSafeCallReceiver(c: Call): Either[String, Option[AstNode]] =
    if (ktSafeActive.contains(c.id())) Right(None) else ktSafeReceiver(c)

  private def ktLowering[T](c: Call)(body: => T): T = {
    ktSafeActive += c.id()
    try body finally ktSafeActive -= c.id()
  }

  private def ktMentions(v: ujson.Value, name: String): Boolean = v match {
    case o: ujson.Obj => (o.value.get("k").contains(ujson.Str("name")) && o.value.get("v").contains(ujson.Str(name))) ||
                         o.value.values.exists(ktMentions(_, name))
    case a: ujson.Arr => a.value.exists(ktMentions(_, name))
    case _ => false
  }

  def ktSafeCallV(c: Call): (List[ujson.Obj], ujson.Obj) = ktSafeCallReceiver(c) match {
    case Left(label) => (Nil, hole(label))
    case Right(None) => ktLowering(c)(exprV(c))
    // A re-readable receiver is read for the test and again for the member, which needs
    // no temporary, so a position without a prelude stays one.
    case Right(Some(r)) if pureNode(r) =>
      val (np, nv) = ktLowering(c)(exprV(c))
      if (np.isEmpty) (Nil, ktCond(ktIsNull(expr(r)), ktUnit, nv))
      else {
        val out = freshExprVTemp()
        (List(ktIf(ktIsNull(expr(r)), ktAssign(out, ktUnit), seqOf(np :+ ktAssign(out, nv)))), ktName(out))
      }
    case Right(Some(r)) =>
      val (rp, rv) = exprV(r)
      val t = freshExprVTemp()
      val out = freshExprVTemp()
      ktReceiverTemp(r.id()) = ktName(t)
      val (np, nv) = try ktLowering(c)(exprV(c)) finally ktReceiverTemp -= r.id()
      if (!ktMentions(ujson.Arr.from(np :+ nv), t)) (Nil, hole("op:safe-call:receiver-unread"))
      else (rp ++ List(ktAssign(t, rv),
                       ktIf(ktIsNull(ktName(t)), ktAssign(out, ktUnit), seqOf(np :+ ktAssign(out, nv)))),
            ktName(out))
  }

  def ktSafeCallPure(c: Call): ujson.Obj = ktSafeCallReceiver(c) match {
    case Left(label) => hole(label)
    case Right(None) => ktLowering(c)(expr(c))
    case Right(Some(r)) =>
      if (!pureNode(r)) hole("op:safe-call:value-position")
      else ktCond(ktIsNull(expr(r)), ktUnit, ktLowering(c)(expr(c)))
  }

  /** The value of `n` with Kotlin's `?.` short-circuit made explicit (`ktSafeCallV`). */
  def ktSafeValue(n: AstNode): Either[String, (List[ujson.Obj], ujson.Obj)] =
    ktSafeReceiver(n).map(_ => exprV(n))

  /** The value of a re-readable `n` -- a name, a field chain, or such a chain through
    * `?.` -- with its short-circuits explicit; `Left` for anything else. */
  def ktPureSafe(n: AstNode): Either[String, ujson.Obj] =
    ktSafeReceiver(n).flatMap { _ =>
      if (pureNode(n)) Right(expr(n)) else Left("op:elvis:safe-call-receiver")
    }

  /** `a ?: b`, in a position with a prelude. */
  def ktElvisV(c: Call): (List[ujson.Obj], ujson.Obj) = ktSorted(c) match {
    case left :: right :: Nil =>
      ktSafeValue(left) match {
        case Left(label) => (Nil, hole(label))
        case Right((lp, lv)) =>
          val (rp, rv) = ktBranchV(right)
          val t = freshExprVTemp()
          (lp ++ List(ktAssign(t, lv),
                      ktIf(ktIsNull(ktName(t)), seqOf(rp ++ rv.map(ktAssign(t, _)).toList), skip)),
           ktName(t))
      }
    case _ => (Nil, hole("op:elvis:arity"))
  }

  /** `a ?: b` where there is no prelude: `a` is read twice, so it must be pure. */
  def ktElvisPure(c: Call): ujson.Obj = ktSorted(c) match {
    case left :: right :: Nil =>
      val lv = ktPureSafe(left)
      val (rp, rv) = ktBranchV(right)
      (lv, rv) match {
        case (Right(l), Some(r)) if rp.isEmpty => ktCond(ktIsNull(l), r, l)
        case (Left(label), _) if label != "op:elvis:safe-call-receiver" => hole(label)
        case _ => hole("op:elvis:value-position")
      }
    case _ => hole("op:elvis:arity")
  }

  /** Entries, tried in order. `tests` empty means `else`. */
  case class KtEntry(tests: Option[List[Either[String, (List[ujson.Obj], ujson.Obj)]]], body: List[AstNode])

  /** The statements that try `entries` in order, run the first matching body through
    * `onBody`, and run `noMatch` when none matches. A condition with a prelude is
    * evaluated only once the conditions before it have failed (`a, b ->` is `a || b`). */
  def ktChain(entries: List[KtEntry], onBody: List[AstNode] => List[ujson.Obj],
              noMatch: List[ujson.Obj]): List[ujson.Obj] = entries match {
    case Nil => noMatch
    case KtEntry(None, body) :: _ => onBody(body)
    case KtEntry(Some(tests), body) :: rest =>
      val ts = tests.map(_.fold(l => (List.empty[ujson.Obj], hole(l)), identity))
      val (tp, te) =
        if (ts.forall(_._1.isEmpty)) (Nil, ts.map(_._2).reduceLeft((a, b) => ktBin("||", a, b)))
        else {
          val m = freshExprVTemp()
          val first = ts.head._1 :+ ktAssign(m, ts.head._2)
          val more = ts.tail.map { case (p, t) => ktIf(ktNot(ktName(m)), seqOf(p :+ ktAssign(m, t)), skip) }
          (first ++ more, ktName(m))
        }
      tp :+ ktIf(te, seqOf(onBody(body)), seqOf(ktChain(rest, onBody, noMatch)))
  }

  /** `when (s) { ... }` as `<operator>.when`: the subject's prelude and node, then each
    * entry's tests against `subj` and its body node. */
  def ktWhenParts(c: Call, subjValue: ujson.Obj => ujson.Obj)
      : Either[String, (List[ujson.Obj], ujson.Obj, List[KtEntry])] = ktSorted(c) match {
    case (subjB: Block) :: entries if entries.nonEmpty && entries.forall(_.isInstanceOf[Block]) =>
      val subject: Option[(List[ujson.Obj], AstNode, ujson.Obj)] =
        kidsOf(subjB).filterNot(_.isInstanceOf[Local]) match {
          case List(asg: Call) if callName(asg) == "<operator>.assignment" =>
            ktSorted(asg) match {
              case (i: Identifier) :: _ :: Nil => Some((List(stmt(asg)), i, expr(i)))
              case _ => None
            }
          case List(e) if !e.isInstanceOf[Block] => val (p, v) = exprV(e); Some((p, e, v))
          case _ => None
        }
      subject match {
        case None => Left("op:when:subject-shape")
        case Some((sp, sNode, sv)) =>
          val subj = subjValue(sv)
          val parsed = entries.map { e =>
            val eks = ktSorted(e)
            if (eks.isEmpty) KtEntry(Some(List(Left("op:when:branch-unread"))), Nil)
            else ktEntryConditions(e, eks.init) match {
              case Left(label) => KtEntry(Some(List(Left(label))), List(eks.last))
              case Right(List(("else", _, None))) => KtEntry(None, List(eks.last))
              case Right(conds) =>
                KtEntry(Some(conds.map { case (k, t, v) => ktSubjectTest(sNode, subj, k, t, v) }), List(eks.last))
            }
          }
          Right((sp, sv, parsed))
      }
    case _ => Left("op:when:subject-shape")
  }

  /** What an expression `when` with no `else` does when nothing matches. Kotlin only
    * allows that for an exhaustive subject, and the JVM backend's default branch throws
    * `kotlin.NoWhenBranchMatchedException`; a `when` whose value is not visibly used may
    * be a statement, where nothing happens, so that case is a named hole instead. */
  def ktNoMatch(c: Call): List[ujson.Obj] =
    if (ktValueUsed(c, 0))
      List(ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "str", "v" -> "NoWhenBranchMatchedException")))
    else List(holeS("op:when:no-match"))

  /** Is `n`'s value visibly used: returned, assigned, passed to a call, or the body of
    * an entry of a `when` (or a branch of `?:`/`if`) whose own value is used? */
  def ktValueUsed(n: AstNode, depth: Int): Boolean = depth < 32 && (n.astParent match {
    case _: Return => true
    case p: Call if callName(p) == "<operator>.assignment" => ktSorted(p).lastOption.contains(n)
    case p: Call if callName(p) == "<operator>.elvis" || callName(p) == "<operator>.conditional" =>
      ktValueUsed(p, depth + 1)
    case p: Call if !callName(p).startsWith("<operator>") => true
    case b: Block => b.astParent match {
      case w: Call if callName(w) == "<operator>.when" && ktSorted(b).lastOption.contains(n) &&
                      !ktSorted(w).headOption.contains(b) => ktValueUsed(w, depth + 1)
      case _ => false
    }
    case _ => false
  })

  def ktWhenV(c: Call): (List[ujson.Obj], ujson.Obj) = {
    val t = freshExprVTemp()
    val r = freshExprVTemp()
    ktWhenParts(c, _ => ktName(t)) match {
      case Left(label) => (Nil, hole(label))
      case Right((sp, sv, entries)) =>
        val onBody = (body: List[AstNode]) => {
          val (p, v) = ktBranchV(body.head)
          p ++ v.map(ktAssign(r, _)).toList
        }
        (sp ++ (ktAssign(t, sv) :: ktChain(entries, onBody, ktNoMatch(c))), ktName(r))
    }
  }

  /** `<operator>.when` where there is no prelude: only when the subject is a plain local
    * no condition can change, every test and body is prelude-free, and there is an
    * `else`. Otherwise `op:when:value-position`. */
  def ktWhenPure(c: Call): ujson.Obj = {
    val label = "op:when:value-position"
    val subjectOk = ktSorted(c).headOption.toList.flatMap(kidsOf) match {
      case List(i: Identifier) => !isBoxed(localName(i.name))
      case List(_: Literal) => true
      case _ => false
    }
    if (!subjectOk) return hole(label)
    ktWhenParts(c, sv => sv) match {
      case Left(l) => hole(l)
      case Right((sp, _, entries)) if sp.isEmpty =>
        val rendered = entries.map { e =>
          val (p, v) = ktBranchV(e.body.head)
          val tests = e.tests.map(_.map(_.fold(l => (List.empty[ujson.Obj], hole(l)), identity)))
          (tests, p, v)
        }
        val pure = rendered.forall { case (ts, p, v) => p.isEmpty && v.isDefined && ts.forall(_.forall(_._1.isEmpty)) }
        val elseAt = rendered.indexWhere(_._1.isEmpty)
        if (!pure || elseAt < 0) hole(label)
        else rendered.take(elseAt).foldRight(rendered(elseAt)._3.get) { case ((ts, _, v), acc) =>
          ktCond(ts.get.map(_._2).reduceLeft((a, b) => ktBin("||", a, b)), v.get, acc)
        }
      case _ => hole(label)
    }
  }

  /** Statement `when (s) { ... }`: a SWITCH whose body is JUMP_TARGET-per-entry, the
    * entry's text as the JUMP_TARGET's code, and no condition nodes. Conditions are read
    * from that text when they are literals -- decimal integers, characters, simple
    * strings, `true`/`false`, `null`, integer `a..b`/`a until b` ranges, `is T` type
    * tests (`ktTypeTest`) -- and are `op:when:stmt-label-unread` otherwise (a bare entry
    * name, a constant, a call). An entry `E.X` of the subject's own analysed enum is
    * read too (`ktEnumEntryText`). */
  def ktWhenStmt(cs: ControlStructure): ujson.Obj = ktSorted(cs) match {
    case subjN :: (body: Block) :: Nil if !subjN.isInstanceOf[Block] && !subjN.isInstanceOf[JumpTarget] =>
      val bodyKids = ktSorted(body)
      if (bodyKids.isEmpty || !bodyKids.head.isInstanceOf[JumpTarget]) return holeS("op:when:stmt-shape")
      val (sp, sv) = exprV(subjN)
      val t = freshExprVTemp()
      val subj = ktName(t)
      val st = numericType(subjN)
      val boolSubject = bareType(staticTypeOf(subjN)) == "boolean"
      val subjType = bareType(staticTypeOf(subjN)).stripSuffix("?")
      val decimal = "(-?)(0|[1-9][0-9]*)([lL]?)".r
      def intTest(op: String, lit: String): Option[ujson.Obj] = lit match {
        case decimal(neg, digits, suffix) if st.isDefined =>
          val ty = if (suffix.nonEmpty || promoteInt(st.get) == "i64") "i64" else "i32"
          val v = BigInt(digits) * (if (neg.nonEmpty) -1 else 1)
          Some(ktBin(s"num:java:$ty:$op", subj, intLit(v)))
        case _ => None
      }
      def literalTest(text: String): Either[String, ujson.Obj] = {
        val k = ktConditionKind(text)
        if (k == "is") {
          val (neg, spelling) = ktIsText(text)
          ktTypeTest(subjN, subj, true, neg, None, spelling,
                     "op:when:is-type-test", "op:when:is:unknown-type")
        }
        else if (k == "guard") Left("op:when:guard")
        else if (k == "in" || k == "!in") {
          val range = "(?s)\\s*(\\S+?)\\s*(\\.\\.|\\buntil\\b)\\s*(\\S+)\\s*".r
          text.drop(k.length) match {
            case range(lo, op, hi) =>
              (intTest(">=", lo), intTest(if (op == "..") "<=" else "<", hi)) match {
                case (Some(a), Some(b)) =>
                  val r = ktBin("&&", ktNot(ktIsNull(subj)), ktBin("&&", a, b))
                  Right(if (k == "!in") ktNot(r) else r)
                case _ => Left("op:when:stmt-label-unread")
              }
            case _ => Left("op:when:stmt-label-unread")
          }
        }
        else if (ktEnumEntryText(subjType, text).isDefined)
          Right(ktBin("==", subj, typeValue(ktEnumEntryText(subjType, text).get)))
        else if (text == "null") Right(ktIsNull(subj))
        else if (boolSubject && (text == "true" || text == "false"))
          Right(ktBin("==", subj, ujson.Obj("k" -> "bool", "v" -> (text == "true"))))
        else if (text.length >= 2 && text.head == '"' && text.last == '"' &&
                 !text.drop(1).dropRight(1).exists(ch => ch == '"' || ch == '\\' || ch == '$'))
          Right(ujson.Obj("k" -> "mcall", "recv" -> ujson.Obj("k" -> "str", "v" -> text.drop(1).dropRight(1)),
                          "m" -> "equals", "args" -> ujson.Arr(subj)))
        else if (st.contains("u16") && text.length >= 3 && text.head == '\'' && text.last == '\'' &&
                 charLiteralValue(text.drop(1).dropRight(1)).isDefined)
          Right(ktBin("&&", ktNot(ktIsNull(subj)),
            ktBin("num:java:i32:==", subj, intLit(BigInt(charLiteralValue(text.drop(1).dropRight(1)).get)))))
        else intTest("==", text).map(e => ktBin("&&", ktNot(ktIsNull(subj)), e)).toRight("op:when:stmt-label-unread")
      }
      // Segments: each JUMP_TARGET and the statements up to the next one.
      def segments(ks: List[AstNode]): List[(JumpTarget, List[AstNode])] = ks match {
        case (j: JumpTarget) :: rest =>
          val (mine, more) = rest.span(!_.isInstanceOf[JumpTarget])
          (j, mine) :: segments(more)
        case _ => Nil
      }
      val entries = segments(bodyKids).map { case (j, mine) =>
        ktConditionsAt(j.code) match {
          case None => KtEntry(Some(List(Left("op:when:branch-unread"))), mine)
          case Some(List("else")) => KtEntry(None, mine)
          case Some(ts) if ts.contains("else") => KtEntry(Some(List(Left("op:when:branch-unread"))), mine)
          case Some(ts) => KtEntry(Some(ts.map(text => literalTest(text).map(e => (List.empty[ujson.Obj], e)))), mine)
        }
      }
      seqOf(sp ++ (ktAssign(t, sv) :: ktChain(entries, mine => stmts(mine), Nil)))
    case _ => holeS("op:when:stmt-shape")
  }

  def exprV(n: AstNode): (List[ujson.Obj], ujson.Obj) = unwrapMacro(n) match {
    case x if ktReceiverTemp.nonEmpty && ktReceiverTemp.contains(x.id()) => (Nil, ktReceiverTemp(x.id()))
    // Kotlin `r?.m(..)` / `r?.f`: `r` once, then the member only when it is not null.
    case c: Call if ktFile && ktSafeCallReceiver(c) != Right(None) => ktSafeCallV(c)
    case c: Call if hoistedIncrements.contains(c.id) => (Nil, hoistedIncrements(c.id))
    // pysrc2cpg uses RETURN for both `return` and `yield`, including an assignment
    // RHS (`sent = yield value`). Keep suspension explicit for the generator pass;
    // treating this node as a return executes the body too early and loses the frame.
    case r: Return if pyFile && (r.code.trim == "yield" || r.code.trim.startsWith("yield ")) =>
      val (prelude, value) = kidsOf(r).headOption.map(exprV).getOrElse((Nil, ujson.Obj("k" -> "unit")))
      val target = freshExprVTemp()
      val kind = if (r.code.trim.startsWith("yield from ")) "yieldFromS" else "yieldS"
      (prelude :+ ujson.Obj("k" -> kind, "e" -> value, "target" -> target),
       ujson.Obj("k" -> "name", "v" -> target))
    // Kotlin `when (s) { ... }`, `a ?: b`, and `if (c) a else <jump>`: see `ktWhenV`.
    case c: Call if ktFile && callName(c) == "<operator>.when" => ktWhenV(c)
    case c: Call if ktFile && callName(c) == "<operator>.elvis" => ktElvisV(c)
    case c: Call if ktFile && callName(c) == "<operator>.conditional" && kidsOf(c).size == 3 &&
                    ktSorted(c).tail.exists(ktIsJump) =>
      val List(condN, trueN, falseN) = ktSorted(c)
      val (cp, ce) = exprV(condN)
      val (tp, tv) = ktBranchV(trueN)
      val (ep, ev) = ktBranchV(falseN)
      val tmp = freshExprVTemp()
      (cp :+ ujson.Obj("k" -> "ifte", "c" -> ce,
                       "t" -> seqOf(tp ++ tv.map(v => ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> v)).toList),
                       "e" -> seqOf(ep ++ ev.map(v => ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> v)).toList)),
       ujson.Obj("k" -> "name", "v" -> tmp))
    // `if (c) a` with no `else` (kotlin2cpg gives a subjectless `when` entry without an
    // `else` this shape too): the branch runs for its effects, and the value is `Unit`.
    case c: Call if ktFile && callName(c) == "<operator>.conditional" && kidsOf(c).size == 2 =>
      val List(condN, thenN) = ktSorted(c)
      val (cp, ce) = exprV(condN)
      val (tp, tv) = ktBranchV(thenN)
      (cp :+ ujson.Obj("k" -> "ifte", "c" -> ce,
                       "t" -> seqOf(tp ++ tv.map(v => ujson.Obj("k" -> "exprS", "e" -> v)).toList),
                       "e" -> skip),
       ujson.Obj("k" -> "unit"))
    case c: Call if callName(c) == "<operator>.assignment" =>
      kidsOf(c) match {
        case lhs :: rhs :: Nil => assignAsValue(lhs, rhs, None, "op:assignment")
        case _                 => (Nil, hole("assign:arity"))
      }
    case c: Call if assignRightShiftOps.contains(callName(c)) =>
      kidsOf(c) match {
        case lhs :: rhs :: Nil => sourceRightShift(c, assignment = true) match {
          case Some(op) => assignAsValue(lhs, rhs, Some(op), "op:" + opLabel(callName(c)))
          case None => (Nil, hole("op:shiftRight:unknown-signedness"))
        }
        case _ => (Nil, hole("assign:arity"))
      }
    case c: Call if augOps.contains(callName(c)) =>
      kidsOf(c) match {
        case lhs :: rhs :: Nil =>
          assignAsValue(lhs, rhs, Some(augOps(callName(c))), "op:" + opLabel(callName(c)))
        case _ => (Nil, hole("assign:arity"))
      }
    case c: Call if incrOps.contains(callName(c)) =>
      kidsOf(c) match {
        case tgt :: Nil =>
          val opName = callName(c).stripPrefix("<operator>.")
          incrAsValue(tgt, incrOps(callName(c)), opName, postfix = opName.startsWith("post"))
        case _ => (Nil, hole("op:" + callName(c).stripPrefix("<operator>.") + ":arity"))
      }
    // `009-reduce-remaining-holes-4`: `p->pModule->xOpen(args)` reached in a
    // PRELUDE-AWARE position -- try `expr`'s own existing resolution first
    // (the functional-cast/`fnPtrVars`/`fieldFnTargets`/bare-variable paths,
    // all already sound and BYTE-IDENTICAL for anything they already handle),
    // and only on ITS OWN `op:pointerCall` hole fall back to
    // `pointerCallFieldDynamic`'s temp-and-dispatch translation -- which
    // NEEDS a prelude slot `expr` alone cannot provide, which is why this
    // case lives here rather than being folded into `expr` itself.
    case c: Call if callName(c) == "<operator>.pointerCall" =>
      val baseline = expr(c)
      if (!baseline.value.get("k").exists(_.str == "hole")) (Nil, baseline)
      else {
        val realArgs = kidsOf(c).filter(aidx(_) >= 1)
        pointerCallFieldDynamic(c, realArgs).getOrElse((Nil, baseline))
      }
    // Compound-expression pass-through (research.md §3, point 2): thread and
    // concatenate sub-preludes left-to-right, matching source evaluation order.
    case c: Call if rightShiftOps.contains(callName(c)) && kidsOf(c).size == 2 =>
      val List(a, b) = kidsOf(c)
      sourceRightShift(c) match {
        case Some(op) =>
          binopValue(op, a, b)
        case None => (Nil, hole("op:shiftRight:unknown-signedness"))
      }
    case c: Call if pyFile && Set("<operator>.logicalAnd", "<operator>.logicalOr").contains(callName(c)) &&
                    kidsOf(c).size >= 2 =>
      kidsOf(c).map(exprV).reduceRight((lhs, rhs) => pythonLogicalValues(binops(callName(c)), lhs, rhs))
    case c: Call if binops.contains(callName(c)) && kidsOf(c).size == 2 &&
                    !(cLikeFile && kidsOf(c).exists(isCString) && cStringUnsafe.contains(callName(c))) &&
                    // Spec 011 W2: byte-pointer arithmetic/comparison goes through `callExpr`.
                    !(cStringUnsafe.contains(callName(c)) && kidsOf(c).exists(bytePtrExpr) &&
                      bytePointerOp(callName(c), kidsOf(c)).isDefined) =>
      val List(a, b) = kidsOf(c)
      binopValue(binops(callName(c)), a, b, c.typeFullName)
    case c: Call if unops.contains(callName(c)) && kidsOf(c).size == 1 =>
      val (pa, ae) = exprV(kidsOf(c).head)
      (pa, typedUnop(unops(callName(c)), kidsOf(c).head, ae))
    // TS `x!` is `x`; JS `void e` runs `e` in the prelude and is `undefined`.
    case c: Call if jsLikeFile && callName(c) == "<operator>.notNullAssert" && kidsOf(c).size == 1 =>
      exprV(kidsOf(c).head)
    case c: Call if jsLikeFile && callName(c) == "<operator>.void" && kidsOf(c).size == 1 =>
      val (pa, ae) = exprV(kidsOf(c).head)
      (pa :+ ujson.Obj("k" -> "exprS", "e" -> ae), ujson.Obj("k" -> "unit"))
    case c: Call if indexOps.contains(callName(c)) && kidsOf(c).size == 2 =>
      indexRead(c, kidsOf(c), preludeAware = true)
    // `xs[lo:hi:st]` in a prelude-aware position -- `exprV` never routes through
    // `callExpr`, so this mirrors `callExpr`'s slice case exactly, threading each
    // bound's prelude in CPython's evaluation order (receiver, lower, upper, step).
    case c: Call if callName(c) == "<operator>.slice" && pyFile &&
                    asSlice(c).exists(_._2.size == 3) =>
      val (recv, bounds) = asSlice(c).get
      val (prelude, vals) = threadValuesInOrder(exprV(recv) :: bounds.map(sliceBoundV))
      (prelude, sliceValue(vals(0), vals(1), vals(2), vals(3)))
    // `A::k` naming a C++ constant: its value, as in `callExpr` (`cxxConstField`).
    case c: Call if fieldOps.contains(callName(c)) && cppFile && cxxConstField(c).isDefined =>
      (Nil, cxxConstField(c).get)
    case c: Call if fieldOps.contains(callName(c)) && resolvedRef(c).isEmpty &&
                    asField(c).isDefined =>
      val (r, f) = asField(c).get
      val (pr, re) = exprV(r)
      // Same refusal as `callExpr`'s field branch: a `@property` is reached by
      // attribute access, Core has no descriptor protocol, and a missing field on an
      // ordinary object is `unit` rather than a hole. This is the path a plain
      // `return c.prop` actually takes.
      if (isPythonProperty(f)) (pr, hole("call:python-property-access"))
      // Kotlin: an analysed enum's entry, and String/collection properties, as in `callExpr`.
      else if (ktFile && ktEnumEntryOf(c).isDefined) (Nil, typeValue(ktEnumEntryOf(c).get))
      else if (ktFile && ktPropertyMethod(c).isDefined)
        (pr, ujson.Obj("k" -> "mcall", "recv" -> re, "m" -> ktPropertyMethod(c).get, "args" -> ujson.Arr()))
      else (pr, ujson.Obj("k" -> "field", "a" -> re, "f" -> f))
    // Every operand of a call-shaped expression -- a NAMED call's positionals, a method
    // call's RECEIVER and arguments, a computed CALLEE, a class allocation's arguments, and the KEYWORD
    // arguments of any of them -- is threaded through `exprV`, so an impure frontend
    // block (`x = f(a, (y := g()))`, `obj.m(k=h())`, `Cls(a, [t for t in xs])`) hoists
    // into this position's prelude instead of holing as `expr:BLOCK-impure`. The call
    // classification itself is `expr`/`callExpr`'s, unchanged: only the operand VALUES
    // are replaced, and only when at least one operand carries a prelude; otherwise this
    // returns `expr(c)` verbatim.
    //
    // Evaluation order is the contract (Python Language Reference §6.16: "Python
    // evaluates expressions from left to right"; §6.3.4: the primary is evaluated
    // before the arguments, positional arguments before keyword arguments). A hoisted
    // prelude runs BEFORE the whole call, so every operand evaluated earlier in source
    // order than the last effectful one is completed into a fresh temporary first --
    // that keeps its value (and its own exceptions) ahead of the later effects. A
    // literal needs no such save: re-reading it observes nothing.
    case c: Call if !callName(c).startsWith("<operator>") =>
      val baseline = expr(c)
      val kind = baseline.value.get("k").map(_.str).getOrElse("")
      val kids = callOperands(c)
      val lexicalCallee = if (kind == "callV") pythonValueCallee(c) else None
      val implicitReceiver = if (lexicalCallee.isDefined) Nil else namedCallReceiver(c).toList
      val posArgs = implicitReceiver ++ kids.filter(k => aidx(k) >= 1 && !isKeywordArg(k))
      val kwArgs = kids.filter(isKeywordArg)
      val calleeNode = kids.filterNot(isKeywordArg).find(aidx(_) == -1).orElse(kids.headOption)
      val recvNode: Option[AstNode] =
        if (kind == "mcall") javaReceiver(c).orElse(calleeNode.flatMap(asField).map(_._1))
        else None
      val valueCalleeNode = if (kind == "callV") calleeNode else None
      val argsArr = baseline.value.get("args").flatMap(_.arrOpt).map(_.toList).getOrElse(Nil)
      val shapeOk = Set("call", "mcall", "alloc", "callV").contains(kind) &&
        argsArr.length == posArgs.length + kwArgs.length &&
        (kind != "mcall" || recvNode.isDefined) &&
        (kind != "callV" || lexicalCallee.isDefined || valueCalleeNode.isDefined)
      if (!shapeOk) (Nil, baseline)
      else {
        // operands in evaluation order: callee/receiver, positionals, keywords
        val recur: List[(List[ujson.Obj], ujson.Value, Option[String])] =
          (if (lexicalCallee.isDefined)
            List((List.empty[ujson.Obj], lexicalCallee.get: ujson.Value, Some("<callee>")))
           else valueCalleeNode.toList.map { f => val (pf, fe) = exprV(f); (pf, fe: ujson.Value, Some("<callee>")) }) ++
          recvNode.toList.map { r =>
            val (pr, re) = exprV(r)
            // Python evaluates the callable attribute, including descriptor effects,
            // before any argument. Saving only the receiver postpones lookup until
            // after lifted argument statements have already run.
            if (pyFile) (pr, ujson.Obj("k" -> "field", "a" -> re, "f" -> baseline("m")): ujson.Value, Some("<callee>"))
            else (pr, re: ujson.Value, Some("<recv>"))
          } ++
          posArgs.map {
            case sc: Call if callName(sc) == "<operator>.starredUnpack" =>
              (List.empty[ujson.Obj], argExpr(sc), None)
            case a =>
              val (pa, ae) = exprV(a)
              (pa, if (pa.isEmpty) argExpr(a) else ae: ujson.Value, None)
          } ++
          kwArgs.map { a =>
            val (pa, ae) = exprV(a)
            (pa, ae: ujson.Value, Some(argName(a).getOrElse("")))
          }
        val lastEffect = recur.lastIndexWhere(_._1.nonEmpty)
        if (lastEffect < 0) (Nil, baseline)
        // Expanding an iterable can itself fail or read mutable state. Saving
        // just its container before a later effect would not save the expansion.
        else if (recur.take(lastEffect).exists { case (_, e, tag) =>
          tag.contains("<keyword_dict>") || e.objOpt.flatMap(_.get("k")).exists(_.str == "starred")
        }) (Nil, hole("call:effect-after-starred"))
        else {
          val (prelude, values) = threadValuesInOrder(recur.map { case (pa, ae, _) => (pa, ae) })
          val saved = values.zip(recur.map(_._3))
          val recvV = saved.collectFirst { case (v, Some("<recv>")) => v }
          val calleeV = saved.collectFirst { case (v, Some("<callee>")) => v }
          val argVals = saved.filterNot(p => p._2 == Some("<recv>") || p._2 == Some("<callee>")).map {
            case (v, None)                   => v
            case (v, Some("<keyword_dict>")) => ujson.Obj("k" -> "dstarred", "a" -> v): ujson.Value
            case (v, Some(k))                => ujson.Obj("k" -> "kwargE", "n" -> k, "a" -> v): ujson.Value
          }
          val out =
            if (pyFile && kind == "mcall") ujson.Obj("k" -> "callV")
            else ujson.Obj.from(baseline.value.toSeq)
          out("args") = ujson.Arr.from(argVals)
          recvV.foreach(r => out("recv") = r)
          calleeV.foreach(f => out("f") = f)
          (prelude, out)
        }
      }
    // Displays: Python §6.2.5/§6.2.6/§6.2.7 -- "elements are evaluated from left to
    // right". Same order discipline as a call's operands. `{k: v}` is the frontend's
    // `{}` plus stores and never carries children here.
    case c: Call if (callName(c) == "<operator>.listLiteral" || callName(c) == "<operator>.tupleLiteral" ||
                     (pyFile && callName(c) == "<operator>.setLiteral")) && kidsOf(c).nonEmpty =>
      val (prelude, vals) = threadInOrder(kidsOf(c))
      if (prelude.isEmpty) (Nil, expr(c))   // byte-identical when nothing hoists
      else (prelude, displayValue(callName(c), vals))
    // `a in b` / `a is b`: two operands, left before right (§6.16); the left is completed
    // into a temporary when the right carries a prelude.
    case c: Call if Set("<operator>.in", "<operator>.notIn", "<operator>.is", "<operator>.isNot").contains(callName(c)) &&
                    kidsOf(c).size == 2 && !(ktFile && callName(c).startsWith("<operator>.is")) =>
      val (prelude, vals) = threadInOrder(kidsOf(c))
      if (prelude.isEmpty) (Nil, expr(c))   // byte-identical when nothing hoists
      else (prelude, relationValue(callName(c), vals(0), vals(1)))
    // `009-reduce-remaining-holes-4`: `c ? t : e` where `t`/`e` may themselves need
    // a prelude -- SQLite's own extremely common "optional vtable method" idiom,
    // `pVfs->xDelete ? pVfs->xDelete(pVfs,zPath,dirSync) : SQLITE_OK`, where the
    // pointerCall inside the TRUE branch needs `pointerCallFieldDynamic`'s own
    // temp-assignment prelude (the `exprV` case for `<operator>.pointerCall`,
    // above) -- but `callExpr`'s existing `cond` handling builds both branches via
    // plain `expr()`, which has nowhere to put one, so the pointerCall's own
    // baseline-hole fallback was all `expr()` could ever produce here, and
    // `pointerCallFieldDynamic` was silently never even tried. Confirmed live:
    // every one of `sqlite3OsSync`/`sqlite3OsDelete`/`sqlite3OsGetLastError`/...'s
    // own remaining `op:pointerCall` sites is this exact shape.
    //
    // The condition's own prelude is always safe to hoist unconditionally (it
    // always evaluates, in both branches). A branch's prelude is NOT: only the
    // branch actually taken at runtime may run its side effects, so this cannot
    // just concatenate both preludes before the value the way a plain `binop`'s
    // two operands could -- it has to become a real `ifte` STATEMENT, assigning
    // into one fresh temp so the overall expression still yields a value.
    case c: Call if callName(c) == "<operator>.conditional" && kidsOf(c).size == 3 =>
      val List(condN, trueN, falseN) = kidsOf(c)
      val (condPrelude, condE) = exprV(condN)
      val (tPrelude, tE) = exprV(trueN)
      val (ePrelude, eE) = exprV(falseN)
      if (tPrelude.isEmpty && ePrelude.isEmpty)
        (condPrelude, conditionalValue(c, ujson.Obj("k" -> "cond", "c" -> condE, "t" -> tE, "e" -> eE)))
      else {
        val tmp = freshExprVTemp()
        if (pyFile) {
          val state = freshExprVTemp()
          def branch(prelude: List[ujson.Obj], value: ujson.Obj) = seqOf(prelude ++ List(
            ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> value),
            ujson.Obj("k" -> "assign", "x" -> state, "e" -> value.obj.getOrElse(
              "pythonTruthCache", ujson.Obj("k" -> "int", "v" -> 0)))))
          val ifStmt = ujson.Obj("k" -> "ifte", "c" -> condE,
            "t" -> branch(tPrelude, tE), "e" -> branch(ePrelude, eE))
          (condPrelude :+ ifStmt, conditionalValue(c, ujson.Obj("k" -> "name", "v" -> tmp,
            "pythonTruthCache" -> ujson.Obj("k" -> "name", "v" -> state))))
        } else {
          val ifStmt = ujson.Obj("k" -> "ifte", "c" -> condE,
            "t" -> seqOf(tPrelude :+ ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> tE)),
            "e" -> seqOf(ePrelude :+ ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> eE)))
          (condPrelude :+ ifStmt, conditionalValue(c, ujson.Obj("k" -> "name", "v" -> tmp)))
        }
      }
    // `009-reduce-remaining-holes-4`: `(void)e`, `e` IMPURE -- `callExpr`'s own
    // cast-to-void handling keeps `e`'s effects by emitting `expr(e)` directly
    // (the SAME "effects must survive, value is unreadable" reasoning as its own
    // doc comment), which has nowhere to put a prelude -- so an impure `e` that is
    // ITSELF a `pointerCall` needing `pointerCallFieldDynamic`'s temp-assignment
    // prelude could never reach it, identical to the `cond` gap just above.
    // Confirmed live: `robust_open`'s own `(void)osUnlink(z)` (`f & (O_EXCL|
    // O_CREAT)`'s cleanup branch) and `sqlite3OsFileControlHint`'s guarded
    // dispatch are both exactly this shape. Threads `exprV` on the operand
    // instead ONLY for this one impure-void case; every other cast shape falls
    // through to the unchanged `(Nil, expr(other))` fallback below, byte-identical
    // to before.
    case c: Call if callName(c) == "<operator>.cast" && kidsOf(c).size == 2 &&
                    resolveIntType(staticTypeOf(kidsOf(c)(0))).isEmpty &&
                    bareType(staticTypeOf(kidsOf(c)(0))) == "void" &&
                    !pureExpr(kidsOf(c)(1)) =>
      exprV(kidsOf(c)(1))
    // A comprehension in a position that can preserve its evaluation prelude.
    case b: Block if jsLiteral(b).exists(holeFreeJson) => (Nil, jsLiteral(b).get)
    case b: Block =>
      comprehensionLowering(b).getOrElse(blockExprV(b))
    case other => (Nil, expr(other))
  }

  /** No `hole`/`holeS` anywhere inside. A prelude-capable position folds a JS literal
    * (`jsLiteral`) only when its elements translate without one: an element that needs a
    * prelude of its own keeps the old statement-by-statement translation, which runs each
    * element's prelude in order. */
  def holeFreeJson(v: ujson.Value): Boolean = v match {
    case o: ujson.Obj =>
      !o.value.get("k").exists(k => k.str == "hole" || k.str == "holeS") &&
        o.value.values.forall(holeFreeJson)
    case a: ujson.Arr => a.value.forall(holeFreeJson)
    case _            => true
  }

  /** `blockExpr` for a position that HAS a prelude (`exprV`: an argument, an assigned
    * value). The frontend's temporary bindings are hoisted into the prelude IN ORDER
    * instead of being substituted, so an impure `tmpN = e` -- a method call, an
    * allocation, a walrus target -- is evaluated exactly once and in its original order
    * relative to the block's other statements; `blockExpr` had to hole these as
    * `expr:BLOCK-impure` because plain `expr` has nowhere to put a statement. Anything
    * that is not a single-target assignment (a comprehension's loop, a generator) keeps
    * `blockExpr`'s labels, and the C++ constructor shape keeps `ctorAlloc`. The ordering
    * caveat is `exprV`'s own: a hoisted prelude runs before sibling arguments to its
    * LEFT are read, which Python would evaluate first (docs/languages.md §16.D). */
  def blockExprV(b: Block): (List[ujson.Obj], ujson.Obj) = {
    val ks = kidsOf(b).filterNot(_.isInstanceOf[Local])
    val hoistable = ks.nonEmpty && ctorAlloc(ks).isEmpty && ks.init.forall {
      case c: Call if callName(c) == "<operator>.assignment" =>
        kidsOf(c) match { case (_: Identifier) :: _ :: Nil => true; case _ => false }
      case _ => false
    }
    if (!hoistable) (Nil, blockExpr(b))
    else {
      val prefix = stmts(ks.init)
      val (lastPrelude, lastValue) = exprV(ks.last)
      (prefix ++ lastPrelude, lastValue)
    }
  }

  /** Translate a statement list, merging the two-statement C++ stack-construction shape
    * (`x = <operator>.alloc` followed by `Cls.Cls(args)`) into one `Expr.alloc`. See
    * `ctorAlloc` for the expression-position form of the same pattern. */
  @tailrec
  def stmts(ks: List[AstNode], acc: List[ujson.Obj] = Nil): List[ujson.Obj] = ks match {
    case (asg: Call) :: (ctor: Call) :: rest if callName(asg) == "<operator>.assignment" =>
      val merged =
        for {
          tr  <- kidsOf(asg) match {
                   case (i: Identifier) :: r :: Nil => Some((i, r))
                   case _                           => None
                 }
          if isOp(tr._2, "<operator>.alloc") && kidsOf(tr._2).isEmpty
          cls <- ctorClassOf(ctor)
        } yield {
          bindName(localName(tr._1.name),
                   ujson.Obj("k" -> "alloc", "cls" -> cls,
                             "args" -> exprs(kidsOf(ctor).filter(aidx(_) >= 1))))
        }
      merged match {
        case Some(m) => stmts(rest, m :: acc)
        case None    => stmts(ctor :: rest, stmt(asg) :: acc)
      }
    case k :: rest => stmts(rest, stmt(k) :: acc)
    case Nil       => acc.reverse
  }

  /** `007-reduce-remaining-holes-2` US4: lower a `switch` statement to a FLAT sequence
    * of `fell`/`matched` flag updates (one pair of statements per segment, in source
    * order) wrapped in `Stmt.breakBlock` (research.md §4: the one existing construct
    * missing the property `switch` needs -- absorbing a `break` without also absorbing
    * a `continue`, unlike `Stmt.loop`/`Stmt.forIn`).
    *
    * REJECTED design, and why: an earlier version of this function built one `Stmt.ifte`
    * per segment whose `t`/`e` branches threaded into a bottom-up `rests(i) =
    * seq(body_i, rests(i+1))` chain shared BOTH as segment i's own dispatch target AND
    * embedded inside every EARLIER segment's own `rests`. Sharing a `ujson.Obj`
    * *reference* is free in memory, but JSON has no notion of a shared reference: a node
    * reachable from `k` different paths in the tree is serialized `k` times. For `n`
    * segments that is O(n^2) total output size -- confirmed, not assumed, via an
    * out-of-memory crash on SQLite's own `sqlite3VdbeExec` (`src/vdbe.c`, ~190-case
    * opcode dispatch) that reproduced identically even at 4x the default JVM heap,
    * proving it was this quadratic blowup and not merely "a large function needs more
    * memory" (`006-reduce-remaining-holes`'s own `maxHeartbeats` precedent). The flat
    * encoding below has each segment's body appear exactly ONCE in the output, full stop.
    *
    * The encoding: `fell` starts false and is set true the first time either (a) the
    * controlling value matches one of THIS segment's case values, or (b) this is the
    * `default` segment and `matched` (computed ONCE, up front, as the OR of every real
    * case's values, regardless of `default`'s own lexical position) is false. Once
    * `fell` is true, every subsequent segment's body runs unconditionally -- exactly
    * `switch`'s real fallthrough semantics -- until a `break` (`Stmt.brk`) is hit, which
    * propagates out of the flat `Stmt.seq` chain via its ordinary short-circuit-on-
    * non-normal-result behavior (unchanged, existing `execStmt` semantics) straight to
    * the wrapping `breakBlock`, ending the whole dispatch there.
    *
    * The controlling expression is evaluated at most ONCE: `pureExpr` decides whether
    * it is safe to duplicate across every comparison, or must be hoisted into a fresh
    * temp first (the same discipline `006-reduce-remaining-holes` Story 3 established
    * for assignment-as-value's own double-evaluation risk).
    *
    * Empirically confirmed against this Joern version (not assumed): a `switch`'s body
    * `Block` interleaves, per label, a `JumpTarget` (`parserTypeName` `CASTCaseStatement`
    * for `case`, `CASTDefaultStatement` for `default`) immediately followed -- for
    * `case` only -- by a `Literal` sibling holding the label's value; ordinary
    * statements appear between labels exactly as `stmts` already expects. */
  /** Why a Java `switch` cannot be lowered by `switchStmt`, if it cannot. The lowering is
    * the classic statement form with fall-through (JLS §14.11.3). Refused, by name:
    *  - a JumpTarget other than `case`/`default` (an unknown label shape);
    *  - a label constant that is not a literal or a negated literal (an enum constant or a
    *    `static final` field: `expr` would read it as a plain name, which is not the
    *    constant's value);
    *  - the ARROW form (`case 1 -> ...`, Java 14): it has the same CPG shape but does NOT
    *    fall through, so lowering it here would be wrong. The CPG cannot tell the two
    *    apart, so the switch body's source text is read (`javaSwitchTerminators`); a
    *    switch whose labels cannot all be read from it is refused as well. */
  def javaSwitchGap(owner: Option[ControlStructure], bodyKids: List[AstNode],
                    caseValues: List[AstNode]): Option[String] = {
    val labels = bodyKids.collect { case j: JumpTarget => j }
    def literalish(v: AstNode): Boolean = v match {
      case _: Literal => true
      case c: Call if callName(c) == "<operator>.minus" && kidsOf(c).size == 1 =>
        kidsOf(c).head.isInstanceOf[Literal]
      case _ => false
    }
    if (labels.exists(j => j.name != "case" && j.name != "default")) Some("control:SWITCH:java-label-shape")
    else if (!caseValues.forall(literalish)) Some("control:SWITCH:java-non-literal-label")
    else owner.flatMap(javaSwitchTerminators) match {
      case Some(terms) if terms.size == labels.size =>
        if (terms.contains("->")) Some("control:SWITCH:java-arrow") else None
      case _ => Some("control:SWITCH:java-label-unread")
    }
  }

  /** The terminator (`:` or `->`) of every `case`/`default` label directly in a Java
    * switch body, read from the source text (javasrc2cpg gives the labels no line
    * numbers; the SWITCH node has one). From the `switch` keyword on the node's line, the
    * body is the first `{`; the scan tracks brace depth, string/char literals and
    * comments, and at depth 1 takes each `case`/`default` keyword and the first `:` (not
    * `::`) or `->` after it. `None` when the text cannot be read or the body never
    * closes. */
  def javaSwitchTerminators(cs: ControlStructure): Option[List[String]] = {
    val lines = fileLines(currentFile)
    val ln = cs.lineNumber.map(_.intValue).getOrElse(0)
    if (ln < 1 || ln > lines.size) return None
    val text = lines.drop(ln - 1).mkString("\n")
    val sw = "\\bswitch\\b".r.findFirstMatchIn(text).map(_.start).getOrElse(-1)
    if (sw < 0) return None
    var i = text.indexOf('{', sw)
    if (i < 0) return None
    var depth = 0
    val out = scala.collection.mutable.ListBuffer.empty[String]
    var pending = false      // a label keyword seen, its terminator not yet
    var closed = false
    def isWord(c: Char) = c.isLetterOrDigit || c == '_' || c == '$'
    while (!closed && i < text.length) {
      val ch = text.charAt(i)
      if (ch == '/' && i + 1 < text.length && text.charAt(i + 1) == '/') {
        val nl = text.indexOf('\n', i); i = if (nl < 0) text.length else nl
      } else if (ch == '/' && i + 1 < text.length && text.charAt(i + 1) == '*') {
        val end = text.indexOf("*/", i + 2); i = if (end < 0) text.length else end + 2
      } else if (ch == '"' || ch == '\'') {
        var j = i + 1
        while (j < text.length && text.charAt(j) != ch) { if (text.charAt(j) == '\\') j += 1; j += 1 }
        i = j + 1
      } else {
        if (ch == '{') depth += 1
        else if (ch == '}') { depth -= 1; if (depth == 0) closed = true }
        else if (depth == 1 && pending && ch == '-' && i + 1 < text.length && text.charAt(i + 1) == '>') {
          out += "->"; pending = false
        } else if (depth == 1 && pending && ch == ':' && !(i + 1 < text.length && text.charAt(i + 1) == ':')) {
          out += ":"; pending = false
        } else if (depth == 1 && !pending && isWord(ch) && (i == 0 || !isWord(text.charAt(i - 1)))) {
          val w = text.drop(i).takeWhile(isWord)
          if (w == "case" || w == "default") pending = true
          i += w.length - 1
        } else if (depth == 1 && pending && ch == ':' ) { i += 1 }
        i += 1
      }
    }
    if (closed && !pending) Some(out.toList) else None
  }

  def switchStmt(cond: AstNode, bodyNode: AstNode,
                 owner: Option[ControlStructure] = None): ujson.Obj = {
    case class Segment(caseValues: List[AstNode], isDefault: Boolean, body: List[AstNode])

    def consumeLabels(ks: List[AstNode], caseVals: List[AstNode],
                       isDefault: Boolean): (List[AstNode], List[AstNode], Boolean) = ks match {
      case (j: JumpTarget) :: rest if j.parserTypeName == "CASTDefaultStatement" =>
        consumeLabels(rest, caseVals, true)
      // javasrc2cpg spells the labels by NAME (`case` followed by its constant, `default`),
      // with an empty parserTypeName; before this they fell to the defensive case below,
      // so every Java `case` had no value and NO case ever matched -- a silently wrong
      // translation of every Java switch (found by the commons-lang3 oracle once
      // `String.length` stopped holing: `StringUtils.repeat` fell off its switch).
      case (j: JumpTarget) :: rest if javaFile && j.name == "default" =>
        consumeLabels(rest, caseVals, true)
      case (j: JumpTarget) :: (v: AstNode) :: rest if javaFile && j.name == "case" =>
        consumeLabels(rest, caseVals :+ v, isDefault)
      case (j: JumpTarget) :: (v: AstNode) :: rest if j.parserTypeName == "CASTCaseStatement" =>
        consumeLabels(rest, caseVals :+ v, isDefault)
      // Defensive only: no other JumpTarget shape is expected inside a SWITCH body per
      // this file's own empirical inspection; consumed with no value rather than looping.
      case (_: JumpTarget) :: rest => consumeLabels(rest, caseVals, isDefault)
      case _ => (ks, caseVals, isDefault)
    }

    def segmentsOf(ks: List[AstNode]): List[Segment] = ks match {
      case Nil => Nil
      case _ =>
        val (afterLabels, caseVals, isDefault) = consumeLabels(ks, Nil, false)
        val (body, rest) = afterLabels.span { case _: JumpTarget => false; case _ => true }
        Segment(caseVals, isDefault, body) :: segmentsOf(rest)
    }

    val bodyKids = kidsOf(bodyNode)
    val segments = segmentsOf(bodyKids)
    val javaGap: Option[String] = if (!javaFile) None else javaSwitchGap(owner, bodyKids, segments.flatMap(_.caseValues))
    if (javaGap.isDefined) return holeS(javaGap.get)

    // The controlling expression, evaluated at most once (see doc comment above).
    val (condPrelude, condVal) =
      if (pureExpr(cond)) (Nil, expr(cond))
      else {
        val tmp = freshExprVTemp()
        (List(ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> expr(cond))),
         ujson.Obj("k" -> "name", "v" -> tmp))
      }

    // A Java `switch` on a String compares with `String.equals` (JLS §14.11.1), not by
    // reference, so a string-literal label is the `equals` method call; Core's Java `==`
    // on strings is the reference-equality hole and must not be used here.
    def caseTest(v: AstNode): ujson.Obj = v match {
      case l: Literal if javaFile && l.code.trim.startsWith("\"") =>
        ujson.Obj("k" -> "mcall", "recv" -> condVal, "m" -> "equals", "args" -> ujson.Arr(expr(v)))
      case _ => ujson.Obj("k" -> "binop", "op" -> "==", "a" -> condVal, "b" -> expr(v))
    }
    def eqOr(vals: List[AstNode]): ujson.Obj =
      vals.map(caseTest)
          .reduceRight((a, b) => ujson.Obj("k" -> "binop", "op" -> "||", "a" -> a, "b" -> b))

    val fellVar = freshExprVTemp()
    val matchedVar = freshExprVTemp()
    def name(v: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> v)
    def boolLit(b: Boolean): ujson.Obj = ujson.Obj("k" -> "bool", "v" -> b)
    def assignBool(x: String, b: Boolean): ujson.Obj = ujson.Obj("k" -> "assign", "x" -> x, "e" -> boolLit(b))
    def not(e: ujson.Obj): ujson.Obj = ujson.Obj("k" -> "unop", "op" -> "!", "a" -> e)
    def and(a: ujson.Obj, b: ujson.Obj): ujson.Obj = ujson.Obj("k" -> "binop", "op" -> "&&", "a" -> a, "b" -> b)

    val allCaseVals = segments.flatMap(s => if (s.isDefault) Nil else s.caseValues)
    val matchedInit = if (allCaseVals.isEmpty) boolLit(false) else eqOr(allCaseVals)

    val init = List(assignBool(fellVar, false), ujson.Obj("k" -> "assign", "x" -> matchedVar, "e" -> matchedInit))

    val segStmts = segments.map { seg =>
      val ownGuard =
        if (seg.isDefault) not(name(matchedVar))
        else if (seg.caseValues.isEmpty) boolLit(false)
        else eqOr(seg.caseValues)
      val setFell = ujson.Obj("k" -> "ifte", "c" -> and(not(name(fellVar)), ownGuard),
                               "t" -> assignBool(fellVar, true), "e" -> skip)
      // `outsideLoopScope`, matching WHILE/DO/FOR's own precedent for their nested
      // bodies: a case body is a fresh scope for the goto-as-break heuristic, defense
      // in depth (the function-wide precondition that heuristic already checks --
      // `insideLoop` already treats SWITCH as a boundary -- makes this
      // belt-and-suspenders rather than load-bearing, but costs nothing).
      val runBody = ujson.Obj("k" -> "ifte", "c" -> name(fellVar),
                               "t" -> outsideLoopScope(seqOf(stmts(seg.body))), "e" -> skip)
      ujson.Obj("k" -> "seq", "a" -> setFell, "b" -> runBody)
    }

    val breakBlockStmt = ujson.Obj("k" -> "breakBlock", "body" -> seqOf(segStmts))
    seqOf(condPrelude ++ init ++ List(breakBlockStmt))
  }

  /** Go multi-value assignment: `a, b = b, a`, `x, y := f()`, `v, ok := m[k]`.
    *
    * Go spec, "Assignment statements": "The assignment proceeds in two phases. First,
    * the operands of index expressions and pointer indirections (including implicit
    * pointer indirections in selectors) on the left and the expressions on the right
    * are all evaluated in the usual order. Second, the assignments are carried out in
    * left-to-right order." So every right-hand value lands in a fresh temporary BEFORE
    * any target is written -- `a, b = b, a` is the swap, not `a = b; b = a`.
    *
    * Two source shapes, both arriving as ONE `<operator>.assignment` whose children are
    * all the operands: (1) as many right-hand expressions as targets -- the children
    * split evenly; (2) a single multi-valued expression (a call returning a tuple,
    * `v.(T)`, `m[k]`, `<-ch`) -- its static type is a tuple `(T1, T2)`, and Core sees
    * the value as a `Val.tuple`, so the targets index it. A child list that is neither
    * is `assign:arity:go-shape`, not a guess. Targets are identifiers (boxed or not),
    * which is every case in the Go corpus; a field or index TARGET keeps
    * `assign:arity:target-shape`, because its own operands belong to phase one and this
    * lowering does not evaluate them there yet. */
  def goTupleAssign(ks: List[AstNode]): ujson.Obj = {
    def isTupleTyped(n: AstNode): Boolean = { val t = staticTypeOf(n); t.startsWith("(") && t.contains(",") }
    def name(v: String): ujson.Obj = ujson.Obj("k" -> "name", "v" -> v)
    def store(target: AstNode, v: ujson.Obj): Option[ujson.Obj] = target match {
      case i: Identifier =>
        val nm = localName(i.name)
        Some(if (isBoxed(nm)) ujson.Obj("k" -> "setField", "r" -> boxRef(nm), "f" -> "v", "v" -> v)
             else ujson.Obj("k" -> "assign", "x" -> nm, "e" -> v))
      case _ => None
    }
    if (ks.size >= 3 && isTupleTyped(ks.last)) {
      // (2): phase one evaluates the one multi-valued expression, once.
      val targets = ks.init
      val (prelude, v) = valueOf(ks.last)
      val tmp = freshExprVTemp()
      val stores = targets.zipWithIndex.map { case (t, i) =>
        store(t, ujson.Obj("k" -> "index", "a" -> name(tmp), "b" -> intLit(BigInt(i)))) }
      if (stores.exists(_.isEmpty)) holeS("assign:arity:target-shape")
      else seqOf(prelude ++ (ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> v) :: stores.flatten))
    } else if (ks.size >= 4 && ks.size % 2 == 0) {
      // (1): phase one evaluates every right-hand expression, in order, into temporaries.
      val (targets, rhss) = ks.splitAt(ks.size / 2)
      val temps = rhss.map(_ => freshExprVTemp())
      val phaseOne = rhss.zip(temps).flatMap { case (r, tmp) =>
        val (prelude, v) = valueOf(r)
        prelude :+ ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> v) }
      val stores = targets.zip(temps).map { case (t, tmp) => store(t, name(tmp)) }
      if (stores.exists(_.isEmpty)) holeS("assign:arity:target-shape")
      else seqOf(phaseOne ++ stores.flatten)
    } else holeS("assign:arity:go-shape")
  }

  /** `target: annotation` with no value. The target's sub-expressions are evaluated in
    * order and its final attribute or item access is not; a simple name evaluates
    * nothing. The annotation is evaluated only outside a function body without
    * `from __future__ import annotations`; a constant or unshadowed builtin there is
    * inert, and anything else stays a named gap rather than being dropped. */
  def bareAnnotation(n: AstNode): Option[ujson.Obj] = {
    def evaluate(parts: List[AstNode]): ujson.Obj = seqOf(parts.flatMap { part =>
      val (prelude, value) = exprV(part)
      prelude :+ ujson.Obj("k" -> "exprS", "e" -> value)
    })
    def lowered(info: ujson.Value)(body: => ujson.Obj): ujson.Obj =
      if (info("annotation").str == "evaluated") holeS("stmt:annotation-evaluation") else body
    pythonSourceInfo(n, "bareAnnotations").flatMap { info =>
      val name = info("name").strOpt
      (info("target").str, n) match {
        case ("name", i: Identifier) if name.contains(i.name) => Some(lowered(info)(skip))
        case ("attribute", x) if asField(x).exists(f => name.contains(f._2) ||
            name.exists(a => f._2.endsWith("__" + a.stripPrefix("__")))) =>
          Some(lowered(info)(evaluate(List(asField(x).get._1))))
        case ("subscript", x: Call) if isOp(x, "<operator>.indexAccess") && kidsOf(x).size == 2 =>
          Some(lowered(info)(evaluate(kidsOf(x).toList)))
        // Another node at the same anchor: not this annotation.
        case _ => None
      }
    }
  }

  /** `*p++ = x`, `a[i++]`, `&a[n++]`: an increment used as a value in a position that cannot
    * hold a prelude. If the statement translates to that hole, run the increment first
    * (`t = p; p++;` for postfix, `++p;` for prefix) and translate the statement again with
    * the node standing for `t` or `p`. `hoistableIncrements` limits this to the cases
    * where moving it cannot be observed. */
  def stmt(n: AstNode): ujson.Obj = {
    val plain = stmtPlain(n)
    val found = hoistableIncrements(unwrapMacro(n))
    if (found.isEmpty || !valueIncrementHole.findFirstIn(ujson.write(plain)).isDefined) plain
    else {
      val moved = found.flatMap { case (c, tgt) =>
        val opName = callName(c).stripPrefix("<operator>.")
        val write = incrStmt(tgt, incrOps(callName(c)), opName)
        if (holeLabelOf(write).nonEmpty) None
        else targetReadExpr(tgt).map { read =>
          if (opName.startsWith("post")) {
            val tmp = freshExprVTemp()
            (c.id, List(ujson.Obj("k" -> "assign", "x" -> tmp, "e" -> read), write),
             ujson.Obj("k" -> "name", "v" -> tmp))
          } else (c.id, List(write), read)
        }
      }
      if (moved.isEmpty) plain
      else {
        moved.foreach { case (id, _, value) => hoistedIncrements(id) = value }
        val body = try stmtPlain(n) finally moved.foreach { case (id, _, _) => hoistedIncrements -= id }
        seqOf(moved.flatMap(_._2) :+ body)
      }
    }
  }

  /** gosrc2cpg puts an `if`'s init clause (`if v := f(); v > 0`) in its own BLOCK,
    * the sibling just before the IF and at the IF's own source position -- also
    * when there is no init, as an empty block. `Some(the IF)` when `b` is one. */
  def goIfInitOf(b: Block): Option[ControlStructure] =
    if (!goFile) None else parentOf(b) match {
      case Some(p: Block) => p.astChildren.collect {
        case cs: ControlStructure if cs.order == b.order + 1 && cs.controlStructureType == "IF" &&
            cs.lineNumber == b.lineNumber && cs.columnNumber == b.columnNumber => cs
      }.headOption
      case _ => None
    }

  /** Can a variable the init block `init` declares not be flattened into the enclosing
    * scope? Go scopes it to the `if` and its branches; gosrc2cpg does not. Inside the
    * `if`, a same-named outer local or parameter is what the identifier refers to, and
    * a same-named package variable is read as a field of the package, so the
    * condition and branches would read the wrong variable, and the flattened init
    * would overwrite the outer one (`v := 1; if v := x; v > 0 { v = v + 10 }; return v`
    * returns 1 in Go). Any other same-named declaration in the function counts too: a
    * later `var v int` lowers without its zero value and would read the leftover init.
    * The one exception is another `if`'s init outside this one: it is assigned before
    * every read of it, like this one. */
  def goIfInitShadows(init: Block, cs: ControlStructure): Boolean = {
    val names = init.astChildren.collect { case l: Local => l.name }.toSet - "_"
    val enclosing = Iterator.iterate(parentOf(init))(_.flatMap(parentOf))
      .takeWhile(_.isDefined).flatten.toSet
    val m = init.method
    names.nonEmpty && (m.parameter.name.l.exists(names) ||
      m.ast.isLocal.l.exists { l =>
        names(l.name) && (parentOf(l) match {
          case Some(pb: Block) => goIfInitOf(pb).forall(enclosing)
          case _ => true
        })
      } ||
      cs.ast.isFieldIdentifier.l.exists { f =>
        names(f.canonicalName) && parentOf(f).exists(p => kidsOf(p).headOption.exists {
          case i: Identifier => i.refsTo.isEmpty
          case _ => false
        })
      })
  }

  lazy val valueIncrementHole = "op:(pre|post)(In|De)crement:value".r

  /** The `++`/`--` nodes of one statement (of an `if`, its condition only) that may run
    * before it: the operand is a local or parameter whose address is never taken, it is
    * named nowhere else in the statement, and the increment is always evaluated. Loop
    * conditions are never offered -- they run more than once. */
  def hoistableIncrements(n: AstNode): List[(Call, Identifier)] = {
    val root: Option[AstNode] = if (!plainCFile) None else n match {
      case c: Call if !incrOps.contains(callName(c)) => Some(c)
      case r: Return => Some(r)
      case s: ControlStructure if s.controlStructureType == "IF" => kidsOf(s).headOption
      case _ => None
    }
    root.toList.flatMap { top =>
      val names = top.ast.isIdentifier.name.l
      def alwaysRuns(x: AstNode): Boolean = x.id == top.id || (parentOf(x) match {
        case Some(up: Call) =>
          val conditional = Set("<operator>.logicalAnd", "<operator>.logicalOr", "<operator>.conditional")
          !(conditional.contains(callName(up)) && aidx(x) != 1) &&
            !Set("<operator>.comma", "<operator>.sizeOf").contains(callName(up)) && alwaysRuns(up)
        case Some(up: Return) => alwaysRuns(up)
        case _ => false
      })
      top.ast.isCall.filter(c => incrOps.contains(callName(c))).l.flatMap { c =>
        kidsOf(c) match {
          case List(i: Identifier) =>
            val nm = localName(i.name)
            val addressTaken = i.method.ast.isCall.name("<operator>.addressOf").l.exists(a =>
              kidsOf(a).headOption.flatMap(rawLocalOrParamName).contains(i.name))
            if (localTypes.contains(i.name) && !declaredGlobals.contains(i.name) && !isGlobalWrite(nm) &&
                !isBoxed(nm) && !strCursorParams.contains(nm) && !addressTaken &&
                names.count(_ == i.name) == 1 && alwaysRuns(c)) Some((c, i))
            else None
          case _ => None
        }
      }
    }
  }

  def stmtPlain(n: AstNode): ujson.Obj = unwrapMacro(n) match {
    case b: Block =>
      val kids = kidsOf(b)
      // An empty `kidsOf` is ambiguous by itself: it is the correct shape for a real
      // no-op body (`{}`, or `{ /* NO-OP */ }`), but it is ALSO what the C frontend
      // produces when it gives up parsing a body it could not fully resolve --
      // silently, with the raw source text still sitting on `.code`. Telling those
      // apart by whether anything survives stripping braces and comments is the
      // difference between "nothing to translate" and "something was dropped
      // on the floor": on the SQLite CPG, 15%+ of core-file functions hit the
      // latter, each exporting as a hole-free `skip` that in fact translated
      // nothing of the function's real body.
      // gosrc2cpg lowers `if [init;] cond {..}` into the enclosing block as two
      // siblings: a BLOCK holding the init clause's statements, then the IF. It
      // records no code on that block, so `.code` reads back as Joern's `<empty>`
      // placeholder, which the strip above takes for dropped source text: every Go
      // `if` written without an init exported with this hole beside its `ifte` (a
      // `clamp` on the Go pr fixture). An init block with no children is the absent
      // init -- exactly `skip`. One with children runs once, ahead of the `ifte`,
      // which is the init's order of evaluation; it is flattened into the enclosing
      // scope, exact unless an init variable's name is bound elsewhere in the
      // function (see `goIfInitShadows`), which keeps the named hole.
      //
      //
      // One zero-child shape is neither: the literal text `<empty>` directly under a
      // control structure is Joern's own placeholder for a clause the source does not
      // have -- the missing init of `for (;i<n;i++)` or the null-statement body of
      // `while (*p++ & 0x80);`. No source text exists there, so `skip` is exact
      // (spec 011 research §26; 116 of the 152 flagged SQLite methods). The same marker
      // is the body of every file's `<global>` method (even `btree.c`'s, which has 210
      // children); with no children it means the file has no top-level statements left
      // under this configuration (`mem0.c`, `os_win.c`, a header of `#define`s), so the
      // module initializer is a no-op. A top-level declaration the parser could not read
      // would be an UNKNOWN child, not an absent one.
      //
      // And a block whose whole text the C preprocessor removes under the recorded
      // configuration (`{ #ifdef USE_LINENOISE ... #endif }`, or a debug-only macro that
      // expands to nothing) is also nothing to translate -- but only when the independent
      // preprocessor oracle `layout/darkif.json` says so for this exact block text; every
      // other zero-child block with real text keeps the hole (spec 011 T063).
      if (goIfInitOf(b).isDefined && kids.isEmpty && b.code.trim == "<empty>") skip
      else if (goIfInitOf(b).exists(goIfInitShadows(b, _))) holeS("stmt:go-if-init")
      else if (kids.isEmpty && b.code.trim == "<empty>" && parentOf(b).exists {
            case _: ControlStructure => true
            case m: Method           => m.name == "<global>"
            case _                   => false
          }) skip
      else if (kids.isEmpty && stripBlockCode(b.code).nonEmpty && isDarkBlock(b)) skip
      else if (kids.isEmpty && stripBlockCode(b.code).nonEmpty) holeS("stmt:empty-ast-children")
      else forPattern(kids).getOrElse(seqOf(stmts(kids)))
    case l: Local => skip   // declarations carry no behaviour here
    // A `static`'s initializer runs once, in the file's setup, not on each call.
    case c: Call if cStaticInitIds.contains(c.id) => skip
    case td: TypeDecl => skip   // a struct/union/typedef/class decl carries no behaviour either
    // A bare annotation (`self.name: str`) is not a read of its target: Joern leaves only
    // the target expression, which lowered as a load and raised AttributeError where
    // CPython runs on (click's `Parameter.__init__`). Lower what §7.2.2 evaluates.
    case a: AstNode if pyFile && bareAnnotation(a).isDefined => bareAnnotation(a).get
    // A module-level `class` statement whose body applies the program's decorators:
    // the class body runs them (§8.7), in source order, before the class exists.
    case c: Call if pyFile && moduleScope && classBodyDecorations(c).nonEmpty =>
      seqOf(classBodyDecorations(c) :+ ujson.Obj("k" -> "exprS", "e" -> expr(c)))
    // `009-reduce-remaining-holes-4`: `UNUSED_PARAMETER(x)`/`UNUSED_PARAMETER2(x,y)`,
    // SQLite's own unused-parameter-warning suppressors (`sqliteInt.h`: `#define
    // UNUSED_PARAMETER(x) (void)(x)`). No preprocessor runs here, so the macro
    // invocation itself survives as a `Call` node -- but Joern ALSO attaches the
    // macro's own expansion as a synthetic trailing `Block` child (confirmed live:
    // `UNUSED_PARAMETER2(NotUsed, NotUsed2)`'s third child is a `Block` containing
    // two `(void)(NotUsed)`/`(void)(NotUsed2)` cast calls), which is exactly the
    // shape `blockExpr` exists to handle for `pysrc2cpg`'s OWN unrelated temp-
    // binding lowering -- landing here by pure structural coincidence, not because
    // this is that pattern, and holing under `expr:BLOCK-prelude` for a construct
    // with no runtime semantics whatsoever. Same argument as `kernelMetaMacros`
    // above: `(void)(x)` discards a pure read and produces no value anyone could
    // observe, so `Stmt.skip` is the exact translation, not an approximation --
    // matched by the macro's own clean `.name` (not `.methodFullName`, which
    // carries a per-including-file prefix like `sqliteInt.h:UNUSED_PARAMETER:
    // ANY(1)`), checked BEFORE any other Call case so the synthetic expansion
    // Block is never even looked at.
    case c: Call if c.name == "UNUSED_PARAMETER" || c.name == "UNUSED_PARAMETER2" => skip
    case r: Return if pyFile && (r.code.trim == "yield" || r.code.trim.startsWith("yield ")) =>
      val (prelude, _) = exprV(r)
      seqOf(prelude)
    case r: Return =>
      kidsOf(r).headOption match {
        case Some(e) =>
          val (prelude, ev) = valueOf(e)
          val returned = if (cppFile && ev("k").str != "hole")
            primitiveInt(currentReturnType).map(t =>
              ujson.Obj("k" -> "unop", "op" -> ("cast:" + t), "a" -> ev)).getOrElse(ev)
            else ev
          seqOf(prelude :+ ujson.Obj("k" -> "ret", "e" -> returned))
        case None => ujson.Obj("k" -> "ret", "e" -> ujson.Obj("k" -> "unit"))
      }
    case c: Call if callName(c) == "<operator>.assignment" =>
      kidsOf(c).filterNot(_.isInstanceOf[Local]) match {
        case lhs :: rhs :: Nil => assignTo(lhs, rhs, None)
        // Go's `a, b = ...` / `x, y := ...`: all operands are children of one assignment.
        case ks if goFile && ks.size >= 3 => goTupleAssign(ks)
        case _                 => holeS("assign:arity")
      }
    case c: Call if augOps.contains(callName(c)) =>
      kidsOf(c) match {
        case lhs :: rhs :: Nil => assignTo(lhs, rhs, Some(augOps(callName(c))))
        case _                 => holeS("assign:arity")
      }
    // `x >>= n`. Same two-operators-one-token problem as `>>`, and the target's type is
    // what decides; an unrecovered type is a hole rather than a guessed sign.
    case c: Call if assignRightShiftOps.contains(callName(c)) =>
      kidsOf(c) match {
        case lhs :: rhs :: Nil =>
          sourceRightShift(c, assignment = true) match {
            case Some(op) => assignTo(lhs, rhs, Some(op))
            case None     => holeS("op:shiftRight:unknown-signedness")
          }
        case _ => holeS("assign:arity")
      }
    case c: Call if incrOps.contains(callName(c)) =>
      kidsOf(c) match {
        case tgt :: Nil =>
          incrStmt(tgt, incrOps(callName(c)),
                   callName(c).stripPrefix("<operator>."))
        case _ => holeS("op:" + callName(c).stripPrefix("<operator>.") + ":arity")
      }
    case c: Call if callName(c) == "<operator>.pass" => skip
    // Python Language Reference §7.3 (The assert statement): `assert expression` "is
    // equivalent to `if __debug__: if not expression: raise AssertionError`", and
    // `assert expression1, expression2` to `... raise AssertionError(expression2)`.
    // `__debug__` "is True under normal circumstances, False when optimization is
    // requested (command line option -O)"; the oracle's CPython runs without `-O`, so the
    // check is on. The message is evaluated only on failure -- the else-branch gives that.
    case c: Call if pyFile && callName(c) == "<operator>.assert" && kidsOf(c).nonEmpty =>
      val ks = kidsOf(c)
      // The condition always runs, so its prelude hoists before the test; the message
      // is evaluated only on failure (§7.3), so it stays where it is.
      val (condPrelude, condV) = exprV(ks.head)
      val (messagePrelude, messageVals) = threadInOrder(ks.tail)
      seqOf(condPrelude :+ ujson.Obj("k" -> "ifte", "c" -> condV, "t" -> skip,
                "e" -> seqOf(messagePrelude :+ ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "unop",
                         "op" -> "py:exception:AssertionError",
                         "a" -> ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr.from(messageVals)))))))
    case c: Call if callName(c) == "<operator>.raise" =>
      if (pyFile) pythonRaise(c)
      else kidsOf(c).headOption match {
        case Some(e) =>
          val (prelude, v) = exprV(e)
          seqOf(prelude :+ ujson.Obj("k" -> "raise", "e" -> v))
        // A bare `raise` re-raises the exception in flight; Core has no such notion.
        case None    => holeS("op:raise-bare")
      }
    case c: Call if callName(c) == "<operator>.delete" =>
      kidsOf(c) match {
        case (i: Identifier) :: Nil => ujson.Obj("k" -> "del", "x" -> i.name)
        // `del d[k]` / `del xs[i]` on a boxed container: `Stmt.delIndex` (boxed
        // containers, docs/boxed-containers.md §2). Python only, because only Python
        // boxes -- under any other dialect the container is a value with no identity to
        // delete from, and the hole stays. Deliberately NOT emitted before the
        // switchover: then it would have swapped a static hole for a statement that
        // holed at run time, a smaller count for identical behaviour.
        case (x: AstNode) :: Nil if pyFile && asIndex(x).isDefined =>
          val (recv, idx) = asIndex(x).get
          val (prelude, vals) = threadInOrder(List(recv, idx))
          seqOf(prelude :+ ujson.Obj("k" -> "delIndex", "a" -> vals(0), "i" -> vals(1)))
        // `del o.f` removes a binding from an object; Core's `del` only unbinds a
        // variable, so translating it would be a lie.
        case (x: AstNode) :: Nil if isOp(x, "<operator>.indexAccess") => holeS("op:delete-index")
        case (x: AstNode) :: Nil if asField(x).isDefined => holeS("op:delete-field")
        // `del xs[lo:hi:st]` -- the constructor `op:delete-slice` was waiting for.
        case (x: Call) :: Nil if callName(x) == "<operator>.slice" && pyFile =>
          asSlice(x) match {
            case Some((recv, bounds)) if bounds.size == 3 =>
              ujson.Obj("k" -> "delSlice", "r" -> expr(recv),
                        "lo" -> sliceBoundJson(bounds(0)), "hi" -> sliceBoundJson(bounds(1)),
                        "st" -> sliceBoundJson(bounds(2)))
            case _ => holeS("op:delete-slice-shape")
          }
        case (x: Call) :: Nil if callName(x).startsWith("<operator>") =>
          holeS("op:delete-" + callName(x).stripPrefix("<operator>."))
        case _ => holeS("op:delete-shape")
      }
    // A sequential model cannot validate synchronization. Even its sequential
    // effects can be observable (local_irq_save writes flags; argument evaluation
    // can have side effects). Preserve that boundary instead of silently skipping.
    case c: Call if syncPrimitives.contains(callName(c).split("\\.").last) =>
      holeS("effect:kernel-sync:" + callName(c).split("\\.").last)
    // `009-reduce-remaining-holes-4`: `exprV`, not plain `expr` -- a bare CALL
    // statement (result discarded) is exactly where `p->pModule->xOpen(args);`,
    // a `pointerCall` with no assignment around it at all, shows up, and
    // `pointerCallFieldDynamic`'s own translation needs a prelude slot for its
    // temp assignment that plain `expr` has nowhere to put. `exprV`'s own
    // fallback for anything it does not handle specially is `(Nil, expr(n))`,
    // so this is byte-identical to before for every OTHER call shape.
    case c: Call =>
      val (prelude, v) = exprV(c)
      seqOf(prelude :+ ujson.Obj("k" -> "exprS", "e" -> v))
    case cs: ControlStructure =>
      val kids = kidsOf(cs)
      cs.controlStructureType match {
        // `006-reduce-remaining-holes`: an `if` condition is evaluated exactly once,
        // so splicing `exprV`'s prelude ahead of the `ifte` (mirroring how `Return`
        // already splices `valueOf`'s) is exactly as sound here as there.
        case "IF" if kids.size >= 2 =>
          val (prelude, condVal) = exprV(kids(0))
          seqOf(prelude :+ ujson.Obj("k" -> "ifte", "c" -> condVal, "t" -> stmt(kids(1)),
                                     "e" -> (if (kids.size > 2) stmt(kids(2)) else skip)))
        // A loop test's prelude runs at every check, never just before entry.
        case "WHILE" if kids.size >= 2 =>
          // A `while` whose condition is the frontend's synthetic iterator probe only
          // makes sense inside the `for` shape above; on its own it is not a condition.
          if (kids(0).isInstanceOf[Unknown]) holeS("control:WHILE-iterator")
          else {
            val (prelude, cond) = exprV(kids(0))
            conditionedLoop(prelude, cond, outsideLoopScope(stmt(kids(1))))
          }

        // `do B while (C)` is NOT `while (C) B`, and translating it as one was a silent
        // mistranslation: a do-while runs its body at least once, so with `C` initially
        // false the two disagree on the first iteration. Checked against `cc -O0`:
        // `do { n = n + 1; } while (0)` returns 1, `while (0) { n = n + 1; }` returns 0.
        // The translation type-checked and looked right, which is how it survived.
        //
        // The faithful shape is `while (true) { B; if (C) skip else break }`. `break`
        // needs nothing: C's `break` leaves the loop, and so does this one. `continue`
        // does: in a do-while it jumps to the CONDITION TEST, whereas here it would skip
        // the test and spin forever — so each `continue` belonging to this loop becomes
        // `if (C) continue else break`, which is exactly what the standard says. Nested
        // loops keep their own `continue` (`pushDoTest` stops at `loop`/`forIn`), and `C`
        // may be evaluated more than once per source iteration only on paths where the
        // original would have evaluated it too.
        case "DO" =>
          // The C frontend puts the body first, unlike WHILE. Use the
          // CONDITION edge rather than assuming a shared child ordering.
          val conditions = cs.condition.l
          val bodies = kids.filterNot(k => conditions.exists(_.id == k.id))
          (conditions, bodies) match {
            case (List(condition), List(bodyNode)) =>
              val (prelude, cond) = exprV(condition)
              val test = seqOf(prelude :+ ujson.Obj("k" -> "ifte", "c" -> cond, "t" -> skip,
                                   "e" -> ujson.Obj("k" -> "brk")))
              val body = pushDoTest(outsideLoopScope(stmt(bodyNode)), cond, prelude)
              ujson.Obj("k" -> "loop", "c" -> ujson.Obj("k" -> "bool", "v" -> true),
                        "body" -> ujson.Obj("k" -> "seq", "a" -> body, "b" -> test))
            case _ => holeS("control:DO:condition-shape")
          }
        case "FOR"      => forStmt(cs)
        // `007-reduce-remaining-holes-2` US4: see `switchStmt`'s own doc comment for the
        // lowering and why `Stmt.breakBlock` is required, not merely convenient.
        // A Kotlin `when` statement: its JUMP_TARGETs carry no condition nodes, so the
        // C/Java lowering below would match no entry at all. See `ktWhenStmt`.
        case "SWITCH" if ktFile && cs.parserTypeName == "KtWhenExpression" => ktWhenStmt(cs)
        case "SWITCH" if kids.size >= 2 && !goFile => switchStmt(kids(0), kids(1), Some(cs))
        // `goto L` where `L` has been proved to be the single forward exit label of this
        // function, and this `goto` is not inside any loop or switch: see `methodBody`.
        case "GOTO" if gotoAsBreak.isDefined &&
                       kids.map(_.code.trim) == List(gotoAsBreak.get) =>
          ujson.Obj("k" -> "brk")
        // `goto L` where `L` is one of SEVERAL forward exit labels `methodBody` has
        // proved safe (the multi-label generalization `gotoTailStmts` documents) --
        // a fresh copy of `L`'s own tail, re-translated in place. Everything else
        // (a backward jump, a jump into a loop, an unproven label) keeps the
        // `control:GOTO` hole, exactly as before either mechanism existed.
        case "GOTO" if kids.size == 1 && gotoTailStmts.contains(kids.head.code.trim) &&
                       !expandingGotoLabels.contains(kids.head.code.trim) =>
          val label = kids.head.code.trim
          expandingGotoLabels += label
          val result = seqOf(stmts(gotoTailStmts(label)))
          expandingGotoLabels -= label
          result
        case "BREAK"    => ujson.Obj("k" -> "brk")
        case "CONTINUE" => ujson.Obj("k" -> "cont")
        case "ELSE" | "CATCH" | "FINALLY" => seqOf(kids.map(stmt))
        case "TRY"      => tryStmt(cs)
        // JavaScript/TypeScript `throw e`: `Stmt.raise`. Under `.javascript` Core throws
        // the value AS IS (`Semantics.lean`'s `.raise`, the non-Python path) -- JS can
        // throw anything, and `catch (e)` below binds whatever it was. Prelude-aware, so
        // `throw new Error(f())` sequences `f()` before the raise.
        // Java `throw e` (JLS §14.18): the expression is evaluated and the resulting
        // reference is thrown; Core's `.raise` under `.java` raises the value as-is, the
        // same non-Python path JavaScript uses. Which `catch` receives it (§14.20) is
        // the handler dispatch's business, not the throw's.
        // Java `throw new C(args)` with `C` outside the corpus -- `throw new
        // IllegalArgumentException("...")`, the single largest hole on commons-lang3
        // (70 `expr:BLOCK-impure`, every one of them this shape). See `javaThrowNew`.
        // Kotlin's `throw C(args)` has the same CPG shape (kotlin2cpg lowers the
        // constructor call to the same alloc/`<init>`/temp BLOCK) and the same JVM meaning.
        case "THROW" if (javaFile || ktFile) && kids.size == 1 && javaThrowNew(kids.head).isDefined =>
          javaThrowNew(kids.head).get
        case "THROW" if (jsLikeFile || javaFile) && kids.size == 1 =>
          val (prelude, value) = exprV(kids.head)
          seqOf(prelude :+ ujson.Obj("k" -> "raise", "e" -> value))
        case "THROW" if jsLikeFile || javaFile => holeS("control:THROW:shape")
        case t          => holeS("control:" + t)
      }
    case i: Identifier => ujson.Obj("k" -> "exprS", "e" -> expr(i))
    case l: Literal    => ujson.Obj("k" -> "exprS", "e" -> expr(l))
    case m: MethodRef  => pythonDefinitionGap(m).map(holeS).getOrElse(skip)
    // Kotlin puts declarations directly in the file initializer, while other
    // frontends put MethodRefs there. The bodies are separate exported functions.
    case m: Method if moduleScope && List(".kt", ".kts").exists(currentFile.endsWith) => skip
    // A Kotlin LOCAL function (Kotlin spec, Declarations -> Function declaration ->
    // "Local function declaration": declared inside another function, may capture the
    // enclosing scope, and a captured `var` reassigned later is seen by the local
    // function -- capture is by reference). Core's `closure` captures the environment
    // BY VALUE at the definition, so the lowering is exact only when nothing captured
    // is ever reassigned: every free name of the local function must be assigned at most
    // once in the enclosing function (its initialiser) and never by the local function
    // itself. Otherwise it stays a hole that names the reason. The body is exported as
    // its own function; the local name is bound to a closure over it, and a call by
    // that name reaches the closure through `Expr.call`'s variable path.
    case m: Method if List(".kt", ".kts").exists(currentFile.endsWith) =>
      val frees = usedOf.getOrElse(m.fullName, Set.empty[String]) -- boundOf.getOrElse(m.fullName, Set.empty[String])
      val writesFree = m.body.ast.isCall.filter(c => callName(c).startsWith("<operator>.assignment"))
        .l.flatMap(c => kidsOf(c).headOption).collect { case i: Identifier if frees.contains(i.name) => i.name }
      val parent = nestedOf.collectFirst { case (p, kids) if kids.contains(m.fullName) => p }
      def assignCount(p: String, name: String): Int = methodByName.get(p).toList
        .flatMap(_.body.ast.isCall.filter(c => callName(c).startsWith("<operator>.assignment")).l)
        .flatMap(c => kidsOf(c).headOption).count { case i: Identifier => i.name == name; case _ => false }
      val mutated = parent.toList.flatMap(p => frees.filter(n => assignCount(p, n) > 1))
      if (writesFree.nonEmpty || mutated.nonEmpty) holeS("kotlin:local-fn-capture-mutated")
      else ujson.Obj("k" -> "assign", "x" -> m.name, "e" -> ujson.Obj("k" -> "closure", "f" -> mangledFullName(m.fullName)))
    case t: TypeRef    => skip   // a nested `class`, likewise
    case j: JumpTarget => skip
    // `global x` / `nonlocal x` arrive as UNKNOWN nodes carrying their source text; the
    // Python frontend models neither.
    //
    // `global` *is* representable: it rebinds `x` to the module-level frame, and
    // `declGlobal` records that. (The assignments themselves are independently rewritten
    // to `setGlobal` in `assignTo`, so the translation is correct even if `declGlobal`
    // carries no weight in the semantics.)
    //
    // `nonlocal` is **not**. `Expr.closure` captures the enclosing scope *by value*, so a
    // write can never be observed by the frame that owns the variable. Emitting an
    // `assign` here would produce a program that runs and quietly computes the wrong
    // answer, which is the one outcome worse than a hole.
    case u: Unknown if u.code.trim.startsWith("global ") =>
      seqOf(globalDeclNames(u).map(x => ujson.Obj("k" -> "declGlobal", "x" -> x)))
    case u: Unknown if u.code.trim.startsWith("nonlocal ") =>
      // Once every name it mentions is boxed, the declaration itself carries no
      // meaning: the writes already go through the shared cell. If any name is NOT
      // boxed -- the enclosing scope did not bind it before the closure was created,
      // so no box dominates the capture -- this stays the hole it has always been,
      // because a write that cannot reach the owning frame is a wrong answer.
      if (nonlocalDeclNames(u).forall(capturedBoxes.contains)) skip
      else holeS("scope:nonlocal-write")
    // The label carries the frontend's PARSER NODE TYPE, not the source text.
    //
    // It used to be the first word of the code, which made the label space unbounded:
    // V8 alone produced `stmt:UNKNOWN:)`, `stmt:UNKNOWN:}`, `stmt:UNKNOWN:V8_WEAK;` and
    // `stmt:UNKNOWN:requires(!internal::can_use_memcpy_v<InputIt,`. A taxonomy whose
    // cardinality grows with the corpus cannot be counted, compared across runs, or acted
    // on -- the ledger groups by label, so every new source fragment became its own
    // "cause". The parser type is a closed set and says the same thing about the remedy:
    // `CASTProblemDeclaration` means the C preprocessor was not run.
    case u: Unknown if isKernelMeta(u.code) => metaElided += 1; skip
    case u: Unknown    =>
      val kind = Option(u.parserTypeName).map(_.trim).filter(_.nonEmpty).getOrElse("node")
      holeS("stmt:UNKNOWN:" + kind)
    // A `namespace v8 { ... }` is a *naming* construct: it has no runtime effect at all,
    // and the functions and classes inside it are exported as their own entries with
    // their qualified names already on them. Nothing is dropped by skipping it — the
    // block itself never had behaviour to drop. This is the same call `case m: MethodRef`
    // and `case t: TypeRef` already make one line below.
    case nb: NamespaceBlock => skip
    // An import declaration is a *dependency* statement, not behaviour. Go spec, "Import
    // declarations": "An import declaration states that the source file containing the
    // declaration depends on functionality of the imported package and enables access to
    // exported identifiers of that package." The names it brings into scope are resolved
    // by `Ctx.resolve`/the module-object machinery on use; the imported package's own
    // initialisation (`init`, package-level variables) belongs to that package, which is
    // outside the exported program either way. Java/Kotlin/JS `import` is the same kind of
    // declaration. Was `stmt:IMPORT`, 39 of the 149 holes on the Go corpus.
    case _: Import     => skip
    case other         => holeS("stmt:" + other.label)
  }

  /** Normalize Python raises before entering Core's generic exception control.
    * A raw string cannot stand in for an exception instance. Source syntax proves
    * literal values invalid and identifies unshadowed builtin constructors; the
    * dynamic operation refuses the remaining ambiguous instance representation. */
  def pythonRaise(c: Call): ujson.Obj = pythonSourceInfo(c, "raises") match {
    case None => holeS("op:raise-source-metadata")
    case Some(info) =>
      val kind = info("kind").str
      // A bare `raise` inside an `except` handler re-raises the exception being handled
      // (reference §7.8): the handler's pending value, which the dispatch already holds.
      if (kind == "hole" && info("label").str == "op:raise-bare" && pendingExceptions.nonEmpty)
        ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "name", "v" -> pendingExceptions.head))
      else if (kind == "hole") holeS(info("label").str)
      // `raise e` where `e` is an `except ... as e` binding: the exception's class name,
      // which `Stmt.raise` accepts as is (`pythonRaise`). The generic `py:raise` operator
      // below would refuse the bare name as ambiguous, which it is not here.
      else if (kind == "name" && exceptionBindings.contains(info("name").str))
        ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "name", "v" -> info("name").str))
      else if (kind == "class")
        ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "unop",
          "op" -> ("py:exception:" + info("name").str),
          "a" -> ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr())))
      else kidsOf(c).headOption match {
        case None => holeS("op:raise-shape")
        case Some(value) =>
          val (prelude, translated) = valueOf(value)
          val corpusExc = (kind == "name" || kind == "name-call") &&
            pythonHandlers(currentFile).exists(i => isCorpusException(info("name").str, excBasesOf(i)))
          if (corpusExc) {
            // `raise MyErr(a, b)`: CPython evaluates the arguments (they become
            // `BaseException.args`) and raises an instance whose class is `MyErr`. Core's
            // exception is the class name, so the arguments are evaluated for their
            // effects and the NAME is raised; `pythonRaise` accepts it because the
            // renderer put `MyErr` in `Program.excClasses`.
            val argEvals =
              if (kind == "name-call" && translated("k").str == "call")
                translated("args").arr.toList.map(a => ujson.Obj("k" -> "exprS", "e" -> a))
              else Nil
            seqOf(prelude ++ argEvals :+ ujson.Obj("k" -> "raise",
              "e" -> ujson.Obj("k" -> "str", "v" -> info("name").str)))
          } else if (kind == "constructor") {
            if (translated("k").str != "call") holeS("op:raise-constructor-shape")
            else seqOf(prelude :+ ujson.Obj("k" -> "raise", "e" ->
              ujson.Obj("k" -> "unop", "op" -> ("py:exception:" + info("name").str),
                "a" -> ujson.Obj("k" -> "tupleE", "items" -> translated("args")))))
          } else {
            val op = if (kind == "invalid-value") "py:raise-invalid" else "py:raise"
            seqOf(prelude :+ ujson.Obj("k" -> "exprS", "e" ->
              ujson.Obj("k" -> "unop", "op" -> op, "a" -> translated)))
          }
      }
  }

  /** JavaScript `try { body } catch (e) { handler }`: one handler, no type test, so it is
    * `Stmt.tryCatch` directly -- the handler binds `e` to whatever was thrown, which is
    * exactly Core's `tryCatch` binding. The binding name is read from the CPG, not from
    * source text: jssrc2cpg puts the parameter first in the CATCH's block (or as a
    * sibling of it). A `catch {` with no binding (optional catch binding) gets a fresh
    * name nobody can refer to. Any other shape is a hole, because a handler that reads
    * `e` unbound would silently see `undefined`. */
  def jsTryCatch(body: ujson.Obj, c: ControlStructure): ujson.Obj = {
    val bound: Option[(Option[String], List[AstNode])] = kidsOf(c) match {
      case (i: Identifier) :: (b: Block) :: Nil => Some((Some(i.name), kidsOf(b)))
      case (b: Block) :: Nil =>
        kidsOf(b) match {
          case (i: Identifier) :: rest => Some((Some(i.name), rest))
          case rest if c.code.trim.matches("""(?s)catch\s*\{.*""") => Some((None, rest))
          case _ => None
        }
      case _ => None
    }
    bound match {
      case None => holeS("control:TRY-catch-binding")
      case Some((param, handlerKids)) =>
        ujson.Obj("k" -> "tryCatch", "body" -> body,
                  "x" -> param.getOrElse(freshExprVTemp()),
                  "handler" -> seqOf(handlerKids.map(stmt)))
    }
  }

  /** Python try / except / else / finally. Headers come from the original source;
    * CPG CATCH nodes contain only bodies. Builtin exception inheritance is expanded
    * into dispatch over Core's named exception representation. Unsupported dynamic
    * classes, aliases and payload inspection remain explicit holes, not catch-alls. */
  /** Types the corpus itself declares, by JVM full name (`org.apache.commons.lang3.CharRange`). */
  lazy val javaCorpusTypes: Set[String] = cpg.typeDecl.isExternal(false).fullName.toSet

  /** Java `throw new C(args)` for a `C` the corpus does not declare.
    *
    * javasrc2cpg lowers the class instance creation (JLS §15.9.4) into a BLOCK in the
    * throw's expression position -- `$objN = <operator>.alloc`, `C.<init>($objN, args...)`,
    * `$objN` -- and the BLOCK holed as `expr:BLOCK-impure`: the prelude allocates, so it is
    * not a pure renaming `blockExpr` may inline. For a class the corpus declares, the
    * allocation and the constructor body are the program's own and stay on the ordinary
    * path. For a class it does not (`java.lang.IllegalArgumentException`, essentially every
    * `throw` in a utility library), Core has no constructor to run, and what the JVM oracle
    * observes of a thrown exception is its class's simple name (`AutoformDriver`:
    * `getCause().getClass().getSimpleName()`) -- the same payload Core already gives a
    * builtin exception, `.exn (.str "ArithmeticException")` for Java `/` by zero
    * (TypedNumeric.lean). So: the constructor arguments are evaluated for their effects, in
    * order (§15.9.4 step 2 precedes the constructor), then `Stmt.raise (.str <SimpleName>)`.
    * The message is not modelled, and a `catch` of a Java exception is still
    * `control:TRY-handler-language`, so nothing downstream reads the payload that is gone. */
  def javaThrowNew(n: AstNode): Option[ujson.Obj] = n match {
    case b: Block =>
      kidsOf(b).filterNot(_.isInstanceOf[Local]) match {
        case (asg: Call) :: (init: Call) :: (last: Identifier) :: Nil
            if callName(asg) == "<operator>.assignment" && init.name == "<init>" =>
          val cls = init.methodFullName.takeWhile(_ != ':').stripSuffix(".<init>")
          val target = kidsOf(asg) match {
            case (i: Identifier) :: rhs :: Nil if isOp(rhs, "<operator>.alloc") && kidsOf(rhs).isEmpty =>
              Some(i.name)
            case _ => None
          }
          val receiver = kidsOf(init).find(aidx(_) == 0).collect { case i: Identifier => i.name }
          if (target.isEmpty || target != receiver || target.get != last.name ||
              cls.isEmpty || cls == "ANY" || javaCorpusTypes.contains(cls)) None
          else {
            val simple = cls.split('.').last.split('$').last
            val evaluated = kidsOf(init).filter(aidx(_) >= 1).map(exprV).flatMap {
              case (prelude, v) => prelude :+ ujson.Obj("k" -> "exprS", "e" -> v)
            }
            Some(seqOf(evaluated :+ ujson.Obj("k" -> "raise",
                                              "e" -> ujson.Obj("k" -> "str", "v" -> simple))))
          }
        case _ => None
      }
    case _ => None
  }

  def tryStmt(cs: ControlStructure): ujson.Obj = {
    val kids = kidsOf(cs)
    def of(t: String) = kids.collect {
      case c: ControlStructure if c.controlStructureType == t => c
    }
    val catches   = of("CATCH")
    val finallys  = of("FINALLY")
    val elses     = of("ELSE")
    val bodyNodes = kids.filterNot(_.isInstanceOf[ControlStructure])
    val body      = seqOf(bodyNodes.map(stmt))
    if (bodyNodes.isEmpty) holeS("control:TRY-shape")
    else {
      val inner =
        if (catches.isEmpty && elses.isEmpty) body
        else if (catches.isEmpty) holeS("control:TRY-else-without-except")
        else if (jsLikeFile && catches.size == 1 && elses.isEmpty) jsTryCatch(body, catches.head)
        else if (!pyFile) holeS("control:TRY-handler-language")
        else {
          val recovered = for {
            info <- pythonHandlers(currentFile)
            line <- cs.lineNumber
            column <- cs.columnNumber
            key <- pythonSourceKey(currentFile, line, column)
            meta <- info("tries").obj.get(key)
          } yield (info, meta)
          recovered match {
            case None => holeS("control:TRY-source-metadata")
            case Some((_, meta)) if meta("star").bool => holeS("control:TRY-exception-group")
            case Some((_, meta)) if meta("handlers").arr.size != catches.size ||
                meta("else").bool != elses.nonEmpty ||
                meta("finally").bool != finallys.nonEmpty => holeS("control:TRY-handler-shape")
            case Some((info, meta)) =>
              // Use identifiers impossible in Python source. The old __exc and
              // __else_okN names overwrote real locals, even for a plain bare handler.
              val exception = freshExprVTemp()
              val pending = ujson.Obj("k" -> "name", "v" -> exception)
              def member(names: ujson.Value): ujson.Obj =
                ujson.Obj("k" -> "inOp", "neg" -> false, "a" -> pending,
                  "b" -> ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr.from(
                    names.arr.map(n => ujson.Obj("k" -> "str", "v" -> n.str)))))
              // A single catch surrounds B. Dispatch inside its handler preserves
              // source order; an exception raised by H never enters a later handler.
              val dispatch = catches.zip(meta("handlers").arr.toList).reverse.foldLeft(
                  ujson.Obj("k" -> "raise", "e" -> pending)) { case (rest, (c, header)) =>
                // `except E as name:` binds `name` to the exception (reference §8.4.1) --
                // here its class name, the value Core has. Allowed only when every use of
                // `name` in the handler is one the class name answers exactly or one the
                // exporter holes (`binding_ok` in the decoder); otherwise the handler
                // keeps its hole rather than let a string stand in for an object.
                val bindingName =
                  if (header("binding") != ujson.Null) Some(header("binding").str) else None
                val bindingOk = header.obj.get("bindingOk").exists(_.bool)
                pendingExceptions = exception :: pendingExceptions
                val selected = bindingName match {
                  case None => stmt(c)
                  case Some(b) if bindingOk =>
                    exceptionBindings += b
                    val body = stmt(c)
                    exceptionBindings -= b
                    seqOf(List(ujson.Obj("k" -> "assign", "x" -> b, "e" -> pending), body))
                  case Some(_) => holeS("control:TRY-handler-binding")
                }
                pendingExceptions = pendingExceptions.drop(1)
                // The corpus's own exception classes named by the clause; a name that is
                // not one of them (an alias, an import Core cannot see) is dynamic.
                val corpusTypes = header.obj.get("corpusTypes").map(_.arr.map(_.str).toList).getOrElse(Nil)
                val builtinTypes = header.obj.get("builtinTypes").map(_.arr.map(_.str).toList).getOrElse(Nil)
                val bb = excBasesOf(info)
                header("kind").str match {
                  case "bare" => selected
                  case "hole" => holeS(header("label").str)
                  case "typed" if !corpusTypes.forall(isCorpusException(_, bb)) =>
                    holeS("control:TRY-handler-type")
                  case "typed" =>
                    // Dispatch on the class name alone. This used to sit behind a guard,
                    // `pending ∈ <every represented name>`, holing (the
                    // `TRY-exception-representation` label) when the pending value was
                    // not one of them -- because nothing stopped `Stmt.raise` from
                    // raising an arbitrary value, and comparing an object against names
                    // would invent a miss. `Stmt.raise` now routes Python values through
                    // `pythonRaise`, and `Autoform/Lang/Core/ExcSafe.lean`
                    // (`execStmt_exn_excSafe`) proves that under `.python` every value
                    // the interpreter ever raises IS a represented class name. The guard
                    // was checking an invariant the semantics now carry; it can go.
                    // The decoder's `accepted` is the builtin closure; `acceptedFor` adds
                    // the corpus classes deriving from any named type (reference §8.4.1,
                    // "or a non-virtual base class").
                    val accepted = (header("accepted").arr.map(_.str).toList ++
                      acceptedFor(builtinTypes ++ corpusTypes, info)).distinct.sorted
                    ujson.Obj("k" -> "ifte",
                      "c" -> member(ujson.Arr.from(accepted.map(n => ujson.Str(n): ujson.Value))),
                      "t" -> selected, "e" -> rest)
                }
              }
              if (elses.isEmpty)
                ujson.Obj("k" -> "tryCatch", "body" -> body, "x" -> exception,
                  "handler" -> dispatch)
              else {
                val flag = freshExprVTemp()
                // Else runs only after normal body completion and outside the catch.
                // Return/break/continue propagate past this trailing conditional.
                seqOf(List(
                  ujson.Obj("k" -> "assign", "x" -> flag,
                    "e" -> ujson.Obj("k" -> "bool", "v" -> true)),
                  ujson.Obj("k" -> "tryCatch", "body" -> body, "x" -> exception,
                    "handler" -> seqOf(List(
                      ujson.Obj("k" -> "assign", "x" -> flag,
                        "e" -> ujson.Obj("k" -> "bool", "v" -> false)), dispatch))),
                  ujson.Obj("k" -> "ifte", "c" -> ujson.Obj("k" -> "name", "v" -> flag),
                    "t" -> seqOf(elses.map(stmt)), "e" -> skip)))
              }
          }
        }
      // Finally encloses both the body and dispatch, including unmatched exceptions.
      if (finallys.isEmpty) inner
      else if (finallys.size == 1)
        ujson.Obj("k" -> "tryFinally", "body" -> inner, "fin" -> stmt(finallys.head))
      else holeS("control:TRY-multiFinally")
    }
  }

  // ---- drive ----------------------------------------------------------------
  // Joern synthesises `<metaClassAdapter>` wrappers that duplicate real methods, plus
  // `<body>` class-body pseudo-methods. Counting them inflates every coverage number, so
  // they are excluded rather than quietly padding the verifiable core. The file-level
  // `<module>`/`<global>` pseudo-methods are excluded from *this* list too, and re-added
  // below as initializers, so they never inflate the function count either.
  lazy val cLikeExts = List(".c", ".h", ".cpp", ".cc", ".cxx", ".hh", ".hpp", ".java", ".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx", ".kt", ".go")
  lazy val cppExts   = List(".c", ".h", ".cpp", ".cc", ".cxx", ".hh", ".hpp")
  // `010-reach-90pct-hole-free`: `cLikeExts` minus `.js`/`.ts` -- see
  // `charLiteralIsNumeric`'s own doc comment for why those two are excluded.
  lazy val charLiteralExts = List(".c", ".h", ".cpp", ".cc", ".cxx", ".hh", ".hpp", ".java", ".kt", ".go")

  /** The name a method is exported under.
    *
    * For C++ this rewrites a **constructor** — whose `fullName` repeats the class, as in
    * `v8.internal.SimpleStringBuilder.SimpleStringBuilder:void(char*,int)` — to
    * `v8.internal.SimpleStringBuilder.__init__`. That is not cosmetic: `evalExpr`'s
    * `.alloc` case runs `ctx.resolveMethod cls "__init__"` and nothing else, so without
    * the rewrite every `Expr.alloc` produced by `ctorAlloc` would allocate an object with
    * no fields, and every subsequent `p->f` would read `unit`. Core's constructor
    * convention is Python's spelling of a universal idea; this is the C++ spelling of the
    * same one, and naming them alike is what makes the two frontends share a semantics.
    *
    * Java's `<init>` and Kotlin's are *not* caught by this rule (their last two segments
    * differ), which is deliberate — they have their own conventions and no evidence here. */
  def exportName(m: Method): String = {
    val fn = mangledFullName(m.fullName)
    if (decoratedApplied.contains(m.fullName)) rawBodyName(m.fullName)
    else if (!cppFile) fn
    else {
      val base = fn.takeWhile(_ != ':')
      val segs = base.split('.').filter(_.nonEmpty).toList
      segs.reverse match {
        case n :: p :: _ if n == p && n != "ANY" => segs.dropRight(1).mkString(".") + ".__init__"
        case _                                   => fn
      }
    }
  }

  /** A method body, translating the kernel's `goto out;` idiom when — and only when — it
    * is a *reducible forward jump to a tail label*, which is structured control flow
    * wearing an unstructured spelling.
    *
    *     A;  if (e) goto out;  B;  out:  C;  return r;
    *
    * is exactly
    *
    *     while (true) { A; if (e) break; B; break }   C;  return r;
    *
    * The `while (true) { ...; break }` runs its body once; a jump inside it is a `break`,
    * which leaves for `C`. Nothing is invented: `Stmt.loop` plus `Stmt.brk` already mean
    * "a block you can jump out of", and that is all this jump is. `return` passes
    * straight through a loop, so the early-return paths are unaffected.
    *
    * **Every one of these conditions is load-bearing**, and each one, dropped, turns the
    * translation from correct into silently wrong rather than into a hole:
    *
    *  - Exactly **one** label in the function, and every jump targets it. Two labels need
    *    two nested wrappers and a choice about which; jumps between them can be
    *    irreducible, and an irreducible flow graph is not structured control flow at all.
    *  - The label is a **direct child of the function body**, so "the rest of the
    *    function" is a suffix of one statement list rather than a jump into the middle of
    *    a nested block.
    *  - Every jump is **before** the label in that list — a *forward* jump. A backward one
    *    is a loop, and this encoding would turn it into a straight line.
    *  - No jump is inside a `for`/`while`/`do`/`switch`. This is the one that would bite:
    *    `break` inside a loop leaves *that* loop, so the jump would land in the wrong
    *    place and the program would still type-check. (`switch` is a hole today, so its
    *    body is not translated at all — but the check does not rely on that.)
    *
    * Measured on `crypto/`: 234 functions contain a jump of this kind, 161 have a single
    * label, 105 of those are forward jumps to a tail label, and 82 also clear the loop
    * condition. The other 152 kept `control:GOTO` until `009-reduce-remaining-holes-4`'s
    * own multi-label generalization below -- see its doc comment for how a MULTIPLE-
    * cascading-label function (SQLite's own dominant real shape: `goto cleanup;` to a
    * shared error-handling tail, sometimes staged through more than one label) is
    * handled too, without needing the "two nested wrappers" this comment used to name
    * as the reason multiple labels stayed unsupported. */
  def methodBody(m: Method): ujson.Obj = {
    val body   = m.body
    val ks     = kidsOf(body)
    val labels = body.ast.collect {
      case j: JumpTarget if j.parserTypeName == "CASTLabelStatement" => j
    }.l
    val jumps  = body.ast.collect {
      case c: ControlStructure if c.controlStructureType == "GOTO" => c
    }.l
    val idx = ks.indexWhere {
      case j: JumpTarget => j.parserTypeName == "CASTLabelStatement"
      case _             => false
    }
    def ancestorsTo(n: AstNode): List[AstNode] = {
      var cur = n; var acc = List.empty[AstNode]; var guard = 0
      while (guard < 500 && !(cur eq body) && parentOf(cur).isDefined) {
        guard += 1; cur = parentOf(cur).get; acc = cur :: acc
      }
      acc
    }
    def insideLoop(n: AstNode): Boolean = ancestorsTo(n).exists {
      case cs: ControlStructure =>
        Set("FOR", "WHILE", "DO", "SWITCH").contains(cs.controlStructureType)
      case _ => false
    }
    def topIndex(n: AstNode): Int = {
      var cur = n; var guard = 0
      while (guard < 500 && parentOf(cur).isDefined && !(parentOf(cur).get eq body)) {
        guard += 1; cur = parentOf(cur).get
      }
      ks.indexWhere(_ eq cur)
    }
    /** `010-reach-90pct-hole-free` US6: generalizes `tailAlwaysExits` below from
      * "is `ks.last` a bare `Return`" to "does a forward scan from this label's
      * own position reach a bare `Return` (truncate there -- everything after is
      * unreachable dead code w.r.t. THIS label, regardless of what it looks
      * like) or a bare `goto` to ANOTHER label whose OWN resolution
      * (recursively, memoized, depth-bounded against a cycle) also terminates."
      *
      * Live-diagnosed as the real shape blocking SQLite's own dominant
      * multi-label idiom: `sqlite3VdbeExec`'s `abort_due_to_error`/
      * `vdbe_return`/`too_big`/`no_mem`/`abort_due_to_interrupt` cluster.
      * `too_big`/`no_mem`/`abort_due_to_interrupt`'s own tails each end in
      * nothing but a BACKWARD `goto abort_due_to_error`; `abort_due_to_error`
      * itself falls through NORMALLY into `vdbe_return`, whose own tail
      * contains the actual `return rc;` partway through, with `too_big`/
      * `no_mem`/`abort_due_to_interrupt`'s own (now genuinely unreachable, once
      * that return fires) code trailing after it in `ks`. `tailAlwaysExits`'s
      * "check only `ks.last`" cannot see this at all: the function's own
      * absolute last statement is `abort_due_to_interrupt`'s trailing `goto
      * abort_due_to_error`, never a `Return` -- but the CHAIN it starts does,
      * unconditionally, terminate in one.
      *
      * Depth-bounded by `labels.size` -- a genuine bound, not a heuristic:
      * there are only that many distinct labels to visit before a cycle is
      * guaranteed, so a chain that has not resolved by then never will.
      * Returns `None` in that case, the same conservative answer a genuine
      * infinite `goto` cycle deserves, never a guess. Memoized because
      * `multiLabelOk` below calls this once per declared label, and each call
      * can itself recurse through several others.
      *
      * Deliberately narrow, matching `tailAlwaysExits`'s own established
      * precedent ("a bare `Return` node, not e.g. an `if`/`else` where both
      * branches return"): only a BARE, top-level `Return` or a BARE, top-level,
      * single-target `goto` decide anything here. Any other top-level statement
      * (an `if`, a call, an assignment, ...) cannot itself transfer control out
      * of this flat list, so the scan simply continues past it.
      *
      * Returns the flattened, fully-resolved statement list to splice in place
      * of a `goto` targeting this label, with every in-scope backward/forward
      * `goto` already "inlined" by concatenation -- so the returned list itself
      * contains no unresolved `goto` to a label this same resolution pass
      * covers, and re-translating it via the ordinary `stmt()`/`gotoTailStmts`
      * dispatch can never recurse back into this computation. */
    val resolvedTailCache = scala.collection.mutable.Map.empty[String, Option[List[AstNode]]]
    def resolvedTailStmts(labelName: String, depth: Int): Option[List[AstNode]] =
      if (depth > labels.size) None
      else resolvedTailCache.getOrElseUpdate(labelName + "@" + depth, {
        val labelIdx = ks.indexWhere { case j: JumpTarget => j.name == labelName; case _ => false }
        if (labelIdx < 0) None
        else {
          val start = labelIdx + 1
          var i = start
          var result: Option[List[AstNode]] = None
          var done = false
          while (!done && i < ks.size) {
            ks(i) match {
              case _: Return =>
                result = Some(ks.slice(start, i + 1))
                done = true
              case g: ControlStructure if g.controlStructureType == "GOTO" =>
                kidsOf(g) match {
                  case List(t) =>
                    val targetName = t.code.trim
                    val targetIdx = ks.indexWhere { case j: JumpTarget => j.name == targetName; case _ => false }
                    if (targetIdx >= 0)
                      result = resolvedTailStmts(targetName, depth + 1).map(inner => ks.slice(start, i) ++ inner)
                  case _ =>
                }
                done = true
              case _ =>
                i += 1
            }
          }
          result
        }
      })

    val targets = jumps.flatMap(g => kidsOf(g).map(_.code.trim)).distinct
    val singleLabelOk =
      jumps.nonEmpty && labels.size == 1 && idx >= 0 && (labels.head eq ks(idx)) &&
      targets == List(labels.head.name) &&
      jumps.forall(g => !insideLoop(g) && { val i = topIndex(g); i >= 0 && i < idx })

    /** `009-reduce-remaining-holes-4`: the general case above's own named limit --
      * "two labels need two nested wrappers and a choice about which" -- doesn't
      * actually need wrappers at all. A bare `Stmt.brk` (what `Stmt.loop`/
      * `Stmt.breakBlock` catch) is exactly as single-level as C's own `break`, so
      * nesting more of either can never let one `break` cross more than its own
      * innermost scope -- that is precisely why C itself has no multi-level break
      * and reaches for `goto` instead. Trying to encode N labels as N nested
      * loop-wrappers therefore cannot work, for the same reason the source needed
      * `goto` rather than `break` in the first place; this file is not going to
      * out-clever that.
      *
      * The actual fix is to stop trying to make `goto` INTO a break, and translate
      * it as what it computationally IS instead: "run the rest of the function
      * starting from here." For a FORWARD jump to a label that is a direct child of
      * the function body, "the rest of the function starting from there" is simply
      * the tail of one already-known statement list (`ks.drop(labelIndex + 1)`) --
      * so a copy of it, re-translated in place at the `goto` site, is exactly as
      * faithful a translation as the label itself falling through to it normally.
      * This is a batch, one-time AST transform (`render_lean.py` runs once, ahead
      * of any proof or execution), so duplicating that tail costs generated-Lean
      * size, never correctness -- unlike inlining at RUNTIME, there is no risk of
      * unbounded blowup from a cycle, because the SAME conditions the single-label
      * case already requires (forward-only, top-level, never inside a loop) rule
      * cycles out structurally: a jump can only ever reach a label AFTER its own
      * position, so recursively re-translating a copied tail that itself contains
      * a `goto` to a STILL-LATER label terminates by strict induction on label
      * position, the same way the fixed-point loops elsewhere in this file
      * terminate by their own bound.
      *
      * Confirmed live against this exact idiom: SQLite's `sqlite3Insert` has two
      * labels, `insert_end` and `insert_cleanup`, `insert_cleanup` strictly after
      * `insert_end` -- every `goto insert_cleanup` needs to skip `insert_end`'s own
      * tail code, while falling through normally runs BOTH in sequence, exactly
      * what a plain tail-copy from each label's own position reproduces without
      * needing to know anything about how many labels came before it. */
    // `009-reduce-remaining-holes-4`: a REAL soundness gap in the multi-label
    // mechanism above, found by actually running its own generated Lean rather
    // than by inspecting the export logic in isolation. `gotoTailStmts(label) =
    // ks.drop(labelIndex + 1)` is spliced in PLACE OF the `goto` node itself --
    // one statement, wherever it sits (often nested inside an `if`'s own
    // then-branch). Once that spliced copy finishes running, if it does so by
    // reaching its OWN end normally (`Ctl.normal`, not an early `.ret`/`.exn`),
    // `execStmt`'s `.seq` case (Semantics.lean) does exactly what it always
    // does after a NORMAL result: keeps going with whatever comes NEXT in the
    // ENCLOSING sequence the `if` itself sits inside -- which is the ORIGINAL,
    // never-removed code that the real `goto` was supposed to skip entirely.
    // Confirmed live: a fixture (`GotoCheck.c`) with two labels and NO trailing
    // `return` (a `void` function correctly falling off the end) produced
    // generated Lean whose `if (e1 != 0) { <mid's tail, spliced> } else { skip
    // }` is followed, UNCONDITIONALLY, by the ORIGINAL untouched tail -- so
    // `record(100)` (which a real `goto mid` must skip) ran on EVERY call,
    // `e1` true or false, and the mid/end tail code ran TWICE whenever `e1` was
    // true. This was silently wrong, not a hole, on every CURRENTLY-COUNTED
    // hole-free function using this mechanism whose trailing code does not
    // itself force an exit -- exactly the failure Constitution Principle III
    // forbids, and this file's own `singleLabelOk` doc comment is careful never
    // to introduce (its `while(true){...; brk}` wrapper cannot have this
    // problem: `Stmt.brk` is never `.normal`, so the loop's own unconditional
    // trailing `brk` always fires before anything past the loop can run).
    //
    // Every jump's own target-tail is a SUFFIX of the SAME `ks`, so they all
    // share one final element -- `ks.last` -- and it suffices to require THAT
    // one statement to be an unconditional `return`: if it is, every spliced
    // copy's own execution necessarily bottoms out in that same `.ret`
    // (Ctl.ret, never `.normal`), so `.seq`'s "keep going" branch can never
    // fire past it, at ANY nesting depth the splice happens to sit at.
    // Deliberately narrow (a bare `Return` node, not e.g. an `if`/`else` where
    // both branches return) -- broader recognition is a possible future
    // extension, not a requirement for soundness, and this file's own
    // precedent throughout is to accept a narrower, provably-safe subset over
    // a broader, harder-to-verify one.
    // `010-reach-90pct-hole-free` US6: the check just above this comment used
    // to be `val tailAlwaysExits = ks.lastOption.exists(_.isInstanceOf[Return])`
    // -- a single, function-wide check that `ks.last` itself is a bare
    // `Return`. `resolvedTailStmts` (above) generalizes this per-label: any
    // `ks.last` that IS a bare `Return` is found by its forward scan too (the
    // exact same check, just reached by walking forward instead of indexing
    // straight to the end), so nothing that used to qualify stops qualifying.
    // `009-reduce-remaining-holes-4`, loop-nesting generalization: NO `!insideLoop(g)`
    // check here, unlike `singleLabelOk` above -- and deliberately so, not an
    // oversight. `insideLoop` was excluded historically because `singleLabelOk`'s
    // OWN mechanism (`Stmt.brk` inside a synthetic `while(true){...}` wrapper) is
    // UNSOUND for a nested goto: `Stmt.brk` only exits the INNERMOST loop it is
    // lexically inside, so a `goto` nested K loops deep would only escape ONE of
    // them, landing in the wrong place. `multiLabelOk`'s OWN mechanism is
    // completely different -- it never uses `brk` at all, it SPLICES a copy of
    // the target label's own tail in place of the `goto` node, wherever that node
    // sits -- and `tailAlwaysExits` (just above) already guarantees that spliced
    // copy's execution bottoms out in an unconditional `Stmt.ret`. Checked
    // directly against `Semantics.lean`'s own `execStmt`: `.loop`'s `.brk` case is
    // the ONLY Ctl variant it catches (`.ret`/`.exn`/`.hole`/`.outOfFuel` all fall
    // through its `| (h₂, r) => (h₂, r)` catch-all, propagating unchanged), and
    // `.breakBlock` (SWITCH's own lowering) is identical -- it catches ONLY
    // `.brk`, explicitly not even `.cont`. So a `.ret` reached anywhere inside a
    // spliced copy propagates cleanly through ANY number of enclosing
    // `.loop`/`.forIn`/`.breakBlock` wrappers, all the way to the function's own
    // top level, regardless of how many loops or switches the `goto` was nested
    // inside. Measured live (diagnostic query, this push): 411 of 829 gotos on
    // the bounded local corpus are inside a loop or switch -- the dominant
    // reason a function fails BOTH mechanisms today -- so this one check removal
    // is expected to be the single highest-leverage step available in the
    // char*-unrelated hole families.
    // `010-reach-90pct-hole-free` US6: the per-jump `gi < labelIndex`
    // forward-only requirement this check used to carry is DROPPED here, not
    // merely relaxed -- once EVERY declared label's own `resolvedTailStmts` is
    // required to resolve (just below), a spliced copy is guaranteed to
    // terminate in `.ret` (never fall through to `.normal`) regardless of
    // whether the ORIGINAL `goto` site sits before or after its target's own
    // position, for exactly the reason `tailAlwaysExits`'s own doc comment
    // above already established for the forward-only case: `.seq`'s "keep
    // going" branch can never fire past an unconditional `.ret`, at any
    // nesting depth. The forward-only restriction was never load-bearing for
    // soundness on its own -- it was a simple, sufficient proxy for "this
    // splice provably terminates," back when the only proof available was "it
    // reaches the shared final element." `resolvedTailStmts` is a strictly
    // more general proof of the same fact.
    val multiLabelOk =
      jumps.nonEmpty && labels.nonEmpty &&
      labels.forall(l => ks.exists(_ eq l)) &&
      targets.forall(t => labels.exists(_.name == t)) &&
      labels.forall(l => resolvedTailStmts(l.name, 0).isDefined) &&
      jumps.forall { g =>
        kidsOf(g).size == 1 && labels.exists(_.name == kidsOf(g).head.code.trim)
      }

    if (singleLabelOk) {
      val saved = gotoAsBreak
      gotoAsBreak = Some(labels.head.name)
      val prefix = seqOf(stmts(ks.take(idx)))
      gotoAsBreak = saved
      val suffix = seqOf(stmts(ks.drop(idx + 1)))
      ujson.Obj("k" -> "seq",
        "a" -> ujson.Obj("k" -> "loop", "c" -> ujson.Obj("k" -> "bool", "v" -> true),
                         "body" -> ujson.Obj("k" -> "seq", "a" -> prefix,
                                             "b" -> ujson.Obj("k" -> "brk"))),
        "b" -> suffix)
    }
    else if (multiLabelOk) {
      val saved = gotoTailStmts
      gotoTailStmts = labels.map(l => l.name -> resolvedTailStmts(l.name, 0).get).toMap
      val result = stmt(body)
      gotoTailStmts = saved
      result
    }
    else stmt(body)
  }

  /** A base class spelled through an import binding (`imported_base` in the sidecar):
    * the corpus class it names when the import resolves to a module of this CPG (the
    * same path arithmetic as `importValue`), or the external marker
    * `<external><module>.<qualname>` when it does not -- `Core.ExternalBases` decides
    * whether that external class is contracted. `None` when the import is inside the
    * CPG but the class is not where it points (a relative import of a name the module
    * does not declare), which stays an unresolved base. */
  def importedBase(file: String, base: ujson.Value): Option[String] =
    base.obj.get("imported").filter(_ != ujson.Null).flatMap { imported =>
      val level = imported("level").num.toInt
      val module = imported("module").str
      val attribute = imported("attribute").str
      val dir = file.split('/').dropRight(1).dropRight(math.max(level - 1, 0)).toList
      val moduleSegs = module.split('.').filter(_.nonEmpty).toList
      if (level > 0) {
        val path = (dir ++ moduleSegs).mkString("/")
        moduleAtTolerant(path).flatMap { m =>
          Some(m + "." + attribute).filter(classByFullName.contains)
        }
      } else {
        // `import a.b.c` then `a.b.c.X`: the module is the longest prefix that is a module
        // of this CPG; the rest is the class path inside it.
        val segs = moduleSegs ++ attribute.split('.').toList
        val inCpg = (segs.length - 1 to 1 by -1).view.flatMap { i =>
          moduleAtTolerant(segs.take(i).mkString("/")).toList
            .map(m => (m, segs.drop(i).mkString(".")))
        }.headOption
        inCpg match {
          case Some((m, cls)) => Some(m + "." + cls).filter(classByFullName.contains)
          case None =>
            // Not in this CPG at all: external. `prefixInCpg` means a same-named package
            // (`collections/` inside Ansible) shadows the stdlib one -- ambiguous, unresolved.
            if (prefixInCpg(segs.mkString("/"))) None
            else Some("<external>" + segs.mkString("."))
        }
      }
    }

  /** Translate one method with the right scope/dialect state installed. `isModule` marks
    * the file-level pseudo-method, where every identifier assignment is a global write. */
  def classDeclarations(mod: String): List[ujson.Value] =
    pythonHandlers(mod.stripSuffix(":<module>")).toList.flatMap { info =>
      info.obj.get("classDeclarations").toList.flatMap(_.arr.toList).map { declaration =>
        val scope = declaration("name").str
        val owner = mod + "." + scope
        val file = mod.stripSuffix(":<module>")
        val bases = declaration("bases").arr.toList.zipWithIndex.map { case (base, index) =>
          if (base("builtinObject").bool) "__builtin.object"
          else base.obj.get("resolvedName").filter(_ != ujson.Null).map(v => mod + "." + v.str)
            .filter(classByFullName.contains)
            .orElse(importedBase(file, base))
            .getOrElse("<unresolved-base>" + owner + ":" + index.toString)
        }
        val attributes = declaration("attributes").arr.toList.map { attribute =>
          val kind = attribute("kind").str
          val value = attribute("value").str
          val target = mod + "." + value
          val resolved = if (kind == "method" || kind == "property")
            methodByName.get(target).map(exportName) else None
          val (emittedKind, emittedValue) =
            if (kind == "method" || kind == "property") resolved match {
              case Some(name) => (kind, name)
              case None => ("opaque", "class-attribute:unresolved-function:" + target)
            }
            // A decorated method: the class attribute holds the decorators' result,
            // written when the class statement runs (`classBodyDecorations`) under
            // the key below. An external or refused decorator stays opaque.
            else if (kind == "decorated")
              (if (decoratedApplied.contains(target)) ("stored", "<classattr>" + target)
               else ("opaque", "class-attribute:decorator"))
            else if (kind == "stored") (kind, "<classattr>" + target)
            else if (kind == "slot") (kind, "<slot>" + target)
            else (kind, value)
          ujson.Obj("name" -> attribute("name"), "kind" -> emittedKind, "value" -> emittedValue)
        }
        val result = ujson.Obj("name" -> owner, "shortName" -> declaration("shortName"),
          "bases" -> ujson.Arr.from(bases), "attributes" -> ujson.Arr.from(attributes))
        for (field <- List("definitionBarrier", "inheritanceBarrier", "slots"))
          declaration.obj.get(field).filter(_ != ujson.Null).foreach(value => result(field) = value)
        result: ujson.Value
      }
    }

  def emit(m: Method, isModule: Boolean): ujson.Obj = {
    currentReturnType = m.methodReturn.typeFullName
    moduleScope  = isModule
    currentClass = enclosingClassOf(m.fullName)
    cLikeFile    = cLikeExts.exists(e => m.filename.toLowerCase.endsWith(e))
    cppFile      = cppExts.exists(e => m.filename.toLowerCase.endsWith(e))
    if (cppFile) {
      // c2cpg drops `unsigned` from some C++ METHOD_RETURN types. Recover the
      // builtin declaration specifiers from this method's CPG source span.
      val marker = ("\\b" + java.util.regex.Pattern.quote(m.name) + "\\s*\\(").r
      marker.findFirstMatchIn(m.code).foreach { found =>
        val prefix = m.code.substring(0, found.start).trim
        val storage = Set("static", "extern", "inline", "constexpr", "consteval", "virtual", "friend")
        val words = prefix.split("\\s+").filterNot(storage.contains).mkString(" ")
        if (resolveIntType(words).nonEmpty) currentReturnType = words
      }
    }
    charLiteralIsNumeric = charLiteralExts.exists(e => m.filename.toLowerCase.endsWith(e))
    def fieldReceiverNames(op: String): Set[String] =
      m.body.ast.isCall.filter(c => callName(c) == op).l.flatMap { c =>
        val ks = kidsOf(c)
        if (ks.size < 2) None else Some(ks(ks.size - 2))
      }.collect { case i: Identifier => i.name }.toSet
    valueReceivers = fieldReceiverNames("<operator>.fieldAccess")
    ptrReceivers   = fieldReceiverNames("<operator>.indirectFieldAccess")
    localTypes   = (m.local.l.map(l => l.name -> l.typeFullName) ++
                    m.parameter.l.map(pp => pp.name -> pp.typeFullName))
                   .filter(_._2 != "ANY").toMap
    inlineStructFields = if (!m.filename.toLowerCase.endsWith(".c") || isModule) Map.empty else
      m.local.l.groupBy(_.name).toList.flatMap { case (name, decls) =>
        if (decls.size != 1 || m.parameter.exists(_.name == name)) None
        else inlineIntegerStruct(decls.head).map(name -> _)
      }.toMap
    genuineLocalNames = m.local.l.filter(_.closureBindingId.isEmpty).map(_.name).toSet ++
                        m.parameter.l.map(_.name).toSet
    currentFile  = m.filename
    declaredGlobals =
      m.body.ast.collect { case u: Unknown if u.code.trim.startsWith("global ") => u }
        .flatMap(globalDeclNames).toSet
    // `t = r.attr` for a plain identifier receiver, collected once per method. A name
    // bound more than once is dropped: which binding a later call sees would be a
    // flow-sensitive question, and this analysis is not.
    boundMethods = m.body.ast.isCall
      .filter(c => callName(c) == "<operator>.assignment").l
      .flatMap { a =>
        kidsOf(a) match {
          case (t: Identifier) :: rhs :: Nil =>
            asField(rhs).collect { case (r: Identifier, f) => t.name -> (r.name, f) }
          case _ => None
        }
      }
      .groupBy(_._1).collect { case (k, List(one)) => k -> one._2 }.toMap
    attrsOf = m.body.ast.isCall
      .filter(c => fieldOps.contains(callName(c))).l
      .flatMap(fa => asField(fa).collect { case (r: Identifier, f) => r.name -> f })
      .groupBy(_._1).map { case (k, vs) => k -> vs.map(_._2).toSet }
    // `003-box-address-taken-locals`: every name whose address is taken anywhere in
    // this method, restricted to the boxable "local" shape (`boxableName` -- depends
    // on `localTypes`/`declaredGlobals`/`moduleScope`/`cppFile`, all set above).
    //
    // `010-reach-90pct-hole-free`: a name feeding an EXTERNAL call at one of its
    // address-of sites (`addressOfFeedsExternalCall`) is NO LONGER excluded --
    // this used to disqualify `nm` from boxing ENTIRELY (spec.md's original
    // SC-001 scoping), so every one of its OTHER, perfectly safe addressOf/
    // indirection sites kept a hole too, purely because ONE unrelated site
    // happened to reach an unresolved function. That was more conservative
    // than sound: `addressOfFeedsExternalCall`'s OWN doc comment already
    // states the reason it is safe not to be -- Core's hole propagation
    // aborts the ENTIRE dynamic execution at the first hole reached (an
    // external call ALWAYS produces one, confirmed against `Semantics.lean`'s
    // own `.call`/`Stdlib.builtin` dispatch: an unresolved name falls through
    // to `.hole s!"call:{f}"` unconditionally), so nothing about how a
    // never-executed external function might have used `nm`'s address can
    // ever be observed by anything that runs afterward. `nm`'s OWN box
    // binding is completely unaffected by what a hole-producing call site
    // does with a copy of its `Val.ref` -- there is no "mixing" risk to guard
    // against, only a call site that was ALREADY going to hole on its own
    // terms, with or without `nm` being boxed. Verified via two dedicated
    // fixtures (see this commit) before this real corpus was re-exported.
    val addrCalls = m.body.ast.isCall.filter(c => callName(c) == "<operator>.addressOf").l
    val candidates: Map[String, List[Call]] =
      addrCalls.flatMap(c => kidsOf(c) match {
        case List(n) => boxableName(n).map(_ -> c)
        case _       => None
      }).groupBy(_._1).map { case (k, vs) => k -> vs.map(_._2) }
    boxedLocals = candidates.keySet
    // Python `nonlocal`: the enclosing scope boxes the name (and gets the prologue),
    // the closure reads and writes the same cell without one. The extractor only
    // reports a name as defined here when it is bound at the top level of this
    // function before the first nested `def`, so the box exists when the closure
    // captures it -- everything else keeps the hole.
    capturedBoxes = Set.empty
    if (pyFile) pythonSignatureInfo(m).foreach { sig =>
      boxedLocals ++= sig("nonlocalDefines").arr.map(_.str).toSet
      capturedBoxes = sig("nonlocalUses").arr.map(_.str).toSet
    }
    // `p -> n`: every pointer-typed local provably aliasing exactly one boxed local
    // for its whole lifetime -- `p = &n` is the ONLY assignment to `p` anywhere in
    // this method (see `ptrAliases`'s own doc comment for why this must be stricter
    // than merely "the only ADDRESS-OF-shaped assignment to `p`").
    ptrAliases = {
      val assigns = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
      val assignCounts = assigns.flatMap { a =>
        kidsOf(a) match { case (t: Identifier) :: _ :: Nil => Some(t.name); case _ => None }
      }.groupBy(identity).view.mapValues(_.size).toMap
      assigns.flatMap { a =>
        kidsOf(a) match {
          case (t: Identifier) :: (rhs: Call) :: Nil
              if callName(rhs) == "<operator>.addressOf" &&
                 assignCounts.getOrElse(t.name, 0) == 1 &&
                 !boxedLocals.contains(localName(t.name)) =>
            kidsOf(rhs) match {
              // The alias TARGET must be in the FINAL `boxedLocals` -- not merely
              // `boxableName`-eligible -- since `boxableName` alone no longer implies
              // membership (a name can be eligible in shape but still excluded for
              // feeding an external call at some OTHER address-of site).
              case List(x) => boxableName(x).filter(boxedLocals.contains).map(localName(t.name) -> _)
              case _       => None
            }
          case _ => None
        }
      }.toMap
    }
    // `003-box-address-taken-locals`, Increment B: candidate out-parameters of THIS
    // method -- a parameter actually dereferenced somewhere in the body, and NOT
    // already boxed under Increment A's own-address-taken case (disjoint by
    // construction, see `closedOutParams`'s doc comment) -- each checked against the
    // whole-program precondition (`closedOutParam`).
    closedOutParams = {
      val derefOperands = m.body.ast.isCall.filter(c => callName(c) == "<operator>.indirection").l
        .flatMap(c => kidsOf(c) match { case List(n) => rawLocalOrParamName(n); case _ => None })
        .toSet
      m.parameter.l
        .filter(p => derefOperands.contains(p.name) && !boxedLocals.contains(localName(p.name)))
        .filter(p => closedOutParam(m, p.index) ||
                     closedOutParamsTransitive.contains((m.fullName, p.index)) ||
                     closedOutParamViaVtableTransitive.contains((mangledFullName(m.fullName), p.index)))
        .map(p => localName(p.name))
        .toSet
    }
    // `004-function-pointer-tracking`: every local/parameter of THIS method assigned
    // a known, non-capturing, in-program function or method value in exactly one
    // place in the entire method (research.md §5, mirroring `ptrAliases`'s own
    // whole-function single-assignment count above, applied to a different RHS
    // shape). Two rounds: `direct` sources (a plain `METHOD_REF`, or `&function`
    // wrapping one -- research.md §1) resolve immediately; `chained` sources (RHS is
    // itself a single-assignment identifier) resolve via a small, bounded
    // fixed-point pass so `op3 = op2 = op1 = add` all resolve to `add`, not just a
    // single hop -- bounded rather than recursive, matching this file's own
    // established style (e.g. `ancestorsTo`'s `guard` counter) since a real chain in
    // source is never more than a handful of assignments long regardless.
    fnPtrVars = {
      val assigns = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
      val assignCounts = assigns.flatMap { a =>
        kidsOf(a) match { case (t: Identifier) :: _ :: Nil => Some(t.name); case _ => None }
      }.groupBy(identity).view.mapValues(_.size).toMap
      // `methodByName.contains(...)` (built from `cpg.method.isExternal(false)`, the
      // same "is this actually one of our own functions" evidence
      // `addressOfFeedsExternalCall` already uses) is REQUIRED here, not optional: a
      // `MethodRef` naming an external/library function is a real value `fnValue`
      // happily represents today, but rewriting a call through it would change that
      // call site's hole from `op:pointerCall` to some OTHER hole shape at
      // evaluation time (the unresolved call name), not leave it "unchanged" as
      // FR-004 requires — silently relabeling a hole is not the same violation as
      // answering wrong, but it is still not what this feature is licensed to do.
      def fnTarget(mr: MethodRef): Option[(String, Boolean)] =
        if (methodByName.contains(mr.methodFullName))
          Some((mangledFullName(mr.methodFullName), capturesEnv.getOrElse(mr.methodFullName, false)))
        else None
      val direct: Map[String, (String, Boolean)] = assigns.flatMap { a =>
        kidsOf(a) match {
          case (t: Identifier) :: (mr: MethodRef) :: Nil if assignCounts.getOrElse(t.name, 0) == 1 =>
            fnTarget(mr).map(localName(t.name) -> _)
          case (t: Identifier) :: (addr: Call) :: Nil
              if assignCounts.getOrElse(t.name, 0) == 1 && callName(addr) == "<operator>.addressOf" =>
            kidsOf(addr) match {
              case List(mr: MethodRef) => fnTarget(mr).map(localName(t.name) -> _)
              case _                   => None
            }
          case _ => None
        }
      }.toMap
      val chained: Map[String, String] = assigns.flatMap { a =>
        kidsOf(a) match {
          case (t: Identifier) :: (src: Identifier) :: Nil if assignCounts.getOrElse(t.name, 0) == 1 =>
            Some(localName(t.name) -> localName(src.name))
          case _ => None
        }
      }.toMap
      var resolved = direct
      var changed  = true
      var guard    = 0
      while (changed && guard < 20) {
        changed = false; guard += 1
        chained.foreach { case (nm, alias) =>
          if (!resolved.contains(nm) && resolved.contains(alias)) {
            resolved += (nm -> resolved(alias)); changed = true
          }
        }
      }
      // The closure-safety guard (research.md §3): a resolved target that captures
      // its enclosing scope is excluded -- `Expr.call name args` dispatches with no
      // captured environment, so translating a call through such a value directly
      // would silently run it with the wrong (empty) captures instead of a hole.
      resolved.collect { case (nm, (target, false)) => nm -> target }
    }
    // `006-reduce-remaining-holes`, Story 5: array/struct locals of THIS method
    // admitted under research.md §5.3's scope boundary -- generalising `003`'s
    // Increment A boundary from scalars to aggregates: never passed as an
    // argument to any call (in-program or external, by value or by address,
    // `argFeedsName`) across the WHOLE function, and (automatically, since these
    // are drawn from `m.local.l`, never `m.parameter.l`) not itself a function
    // parameter.
    // A `Call` here means a REAL call (`!startsWith("<operator>")`) only --
    // Joern represents indexing/assignment/address-of as `Call` nodes too, with
    // the receiver/operands at `aidx >= 1` exactly like a real argument, so
    // scanning every `Call` indiscriminately would misclassify `a[1]`'s own
    // receiver as `a` "escaping" through a call argument. Checked directly
    // against a live fixture this session (`a[1]` wrongly excluded `a` from
    // `boxedArrays` before this filter was added), not merely assumed correct
    // from the operator-call convention alone.
    def nameEverPassedToCall(nm: String): Boolean =
      m.body.ast.isCall.filterNot(c => callName(c).startsWith("<operator>")).l
        .exists(c => kidsOf(c).exists(k => aidx(k) >= 1 && argFeedsName(k, nm)))
    // `007-reduce-remaining-holes-2`: the one narrow exception to the exclusion
    // above -- `nm` still escapes via a call argument, but SAFELY, when EVERY such
    // feeding site is `&nm[idx]`/`&nm.f` (an element/field address, not a bare
    // pass-by-value/decay and not `&nm` naming the whole object -- `argFeedsName`
    // still catches both of those as disqualifying, unconditionally) to an
    // in-program callee whose corresponding parameter is `closedIrefOutParam`-
    // verified across the WHOLE program. `nm` stays boxed and the callee's
    // parameter (populated into `ptrIrefNames` below) reads/writes `nm`'s own
    // storage directly via `derefIref`/`setDerefIref` -- exactly the cross-function
    // interior-pointer case Story 5's own scope boundary originally excluded
    // wholesale, now narrowed to the one shape this can verify sound without a
    // general points-to analysis.
    def nameEscapesSafely(nm: String, wholeObjectAddressOk: Boolean): Boolean =
      m.body.ast.isCall.filterNot(c => callName(c).startsWith("<operator>")).l
        .forall { c =>
          kidsOf(c).filter(k => aidx(k) >= 1 && argFeedsName(k, nm)).forall { k =>
            val elementOrFieldAddress = k match {
              case addr: Call if callName(addr) == "<operator>.addressOf" =>
                kidsOf(addr) match {
                  case List(x) =>
                    asIndex(x).exists { case (r, _) => rawLocalOrParamName(r).map(localName).contains(nm) } ||
                    asField(x).exists { case (r, _) => rawLocalOrParamName(r).map(localName).contains(nm) }
                  case _ => false
                }
              case _ => false
            }
            // `007-reduce-remaining-holes-2`: a WHOLE-OBJECT address (`&nm`, not
            // `&nm[i]`/`&nm.f`) fed to an in-program call is ALSO safe -- but only for
            // a STRUCT (`wholeObjectAddressOk`, set from `isClassType` at the call
            // site below), never an array. `&s` for a class-typed local is aggregate
            // IDENTITY (`addressOfIsAggregate`/`callExpr`'s own `aggregate` branch --
            // `s`'s `Val.ref` already IS its own address, no wrapper), so the callee's
            // parameter receives `s`'s own already-boxed reference directly and every
            // `p->f`/`p.f` on it translates via the ordinary, UNCONDITIONAL
            // `setField`/`field` mechanism -- correct for ANY object-shaped runtime
            // value, needing no `ptrIrefNames`/`closedIrefOutParam`-style per-parameter
            // tracking at all. This is what `boxedLocals` (`003`, scalars) already
            // does for `&n` fed to any in-program call (`addressOfFeedsExternalCall`
            // checks only for an EXTERNAL callee) -- structs get the identical
            // treatment here, closing a real, confirmed "hole-free but dynamically
            // wrong" gap (`setField:*:non-object` at evaluation time) that existed
            // because this exclusion was stricter than `boxedLocals`'s own for no
            // reason specific to structs. An ARRAY'S whole-object address (`&arr`,
            // distinct from decay) is NOT eligible here: unlike a struct, it is not
            // already handled by an existing unconditional mechanism, and today's own
            // `addressOf` handling has no case for it at all (falls to its existing
            // hole) -- extending that is a separate, unverified change this fix does
            // not make.
            val wholeObjectAddress = wholeObjectAddressOk && (k match {
              case addr: Call if callName(addr) == "<operator>.addressOf" =>
                kidsOf(addr) match {
                  case List(x) => argFeedsName(x, nm)
                  case _       => false
                }
              case _ => false
            })
            // `009-reduce-remaining-holes-4`: a BARE array-decay pass -- `nm` itself,
            // no `&` at all (`sqlite3_snprintf(sizeof(zTab), zTab, ...)`) -- is
            // semantically `&nm[0]`, and `closedIrefOutParam`/its transitive closure
            // now accept exactly this shape too (see their own matching case) --
            // reusing the SAME whole-program verification `elementOrFieldAddress`
            // already relies on just below, not a new safety argument. Distinct from
            // `elementOrFieldAddress` (which unwraps an explicit `&nm[i]`/`&nm.f`):
            // `k` here is `nm` directly, un-wrapped, which is exactly what
            // `rawLocalOrParamName` reads without needing to see through an
            // `addressOf` at all.
            val bareArrayDecay = rawLocalOrParamName(k).map(localName).contains(nm)
            val calleeIsInProgram = !callName(c).startsWith("<operator>") && methodByName.contains(callName(c))
            // `011-reach-80pct-structural-rework` US1: the callee no longer has to be PROVEN (whole
            // program) to treat its parameter as an interior pointer. A bare array decays to
            // `irefIndex a 0` and `&a[i]`/`&s.f` are `irefIndex`/`irefField`, all interior-pointer
            // VALUES, and `derefIref`/`setDerefIref`/`irefIndex` now dispatch on the value at run
            // time (stuck, never wrong, on anything they cannot handle). The old closedness proof
            // is kept as a comment-level reference: `closedIrefOutParam(callee, aidx(k))`.
            ((elementOrFieldAddress || bareArrayDecay) && calleeIsInProgram) ||
            (wholeObjectAddress && calleeIsInProgram) ||
            // `010-reach-90pct-hole-free`: a GENUINELY EXTERNAL callee (not found
            // in `methodByName`, this exporter's own whole-program index of
            // functions it actually translates) is safe for ANY shape `k` takes
            // -- element/field address, whole-object address, or a bare
            // by-value/decay pass -- not just the two narrow shapes proven safe
            // above for an IN-PROGRAM callee. The reason is unconditional and
            // does not depend on the shape at all: confirmed against
            // `Semantics.lean`'s own `.call` dispatch, an unresolved callee name
            // (nothing this `Stdlib.builtin` models -- checked live, that table
            // is Python-builtin-shaped: `len`/`str`/`list`/... , nothing
            // C-pointer-mutating) ALWAYS produces `.hole s!"call:{f}"`
            // unconditionally, before evaluating anything about what the
            // callee would have done with its arguments -- so Core never
            // "executes" the external function at all, and the existing
            // "does not risk a WRONG answer... a stale boxed value can never
            // be observed after it" argument (`addressOfFeedsExternalCall`'s
            // own doc comment, already trusted for the scalar case) applies
            // here without modification, for every shape uniformly. This is
            // the ONE case where the shape of `k` genuinely does not matter,
            // because the callee is never actually run either way.
            !calleeIsInProgram
          }
        }
    def nameSafelyBoxable(nm: String, wholeObjectAddressOk: Boolean): Boolean =
      !nameEverPassedToCall(nm) || nameEscapesSafely(nm, wholeObjectAddressOk)
    // `moduleScope` is checked FIRST and unconditionally, mirroring `boxableName`'s
    // own existing precedent for scalar boxing: a `<module>`/`<global>` pseudo-
    // method's own "locals" are actually FILE-SCOPE globals, and every assignment
    // there already goes through `setGlobal`, not a real local binding -- boxing
    // one would create a phantom local no `setGlobal`/`name` read anywhere else in
    // the program would ever see. Missing this exclusion is a confirmed, live bug,
    // not a hypothetical: `test_vdbecov.c`'s own `<global>` initializer declares a
    // 200,000-element file-scope array, and boxing it unconditionally produced a
    // single `Expr.boxFields` with 200,000 fields -- which `render_lean.py` renders
    // as a 200,000-entry Lean list literal, whose `List.cons` chain blew through
    // both `maxHeartbeats` and `maxRecDepth` on a real SQLite build. A *global*
    // array/struct's declaration keeps its existing, unrelated hole
    // (`op:alloc:array-decl`/`op:arrayDecl:size`/etc.) exactly as before Story 5 --
    // Story 5's own scope boundary (research.md §5.3) was written for locals within
    // one function's activation, and a module-scope name was never meant to be in
    // scope for it at all.
    boxedArrays = if (!cppFile || moduleScope) Map.empty else {
      // `008-reduce-remaining-holes-3` US1: `arrayShape` (a literal integer size)
      // is tried FIRST, byte-identical to before this feature -- only when it does
      // NOT match does `resolveMacroArraySize` get a chance, on the SAME bracket
      // contents, via the broader `arrayShapeAny`. This ordering means a literal
      // size is never routed through the macro path, and a non-digit size that
      // `resolveMacroArraySize` cannot resolve (a `sizeof`, multi-term expression,
      // or macro not in this file's own table) falls through to `None` exactly as
      // it did before this feature existed. (`arrayShapeAny` itself is now a
      // top-level `lazy val` -- `009-reduce-remaining-holes-4` reuses it too.)
      val candidates = m.local.l.flatMap { l =>
        localTypes.get(l.name).flatMap { ty =>
          val bt = bareType(ty)
          arrayShape.findFirstMatchIn(bt).map(mt => localName(l.name) -> mt.group(2).toInt)
            .orElse {
              arrayShapeAny.findFirstMatchIn(bt).flatMap { mt =>
                resolveMacroArraySize(mt.group(2), m.filename).map(localName(l.name) -> _)
              }
            }
        }
      }.toMap
      // `009-reduce-remaining-holes-4`: `maxBoxableArraySize` -- a real, confirmed-
      // live BUILD-BREAKING regression, not a hypothetical, and NOT limited to
      // this push's own new struct-array-member mechanism (that val's own doc
      // comment has the original bug report). This site had exactly the same gap
      // from the moment `boxedArrays` was first built (006), just never TRIGGERED
      // in practice until the CPP_DEFINES pipeline fix (this same push) unlocked
      // previously-invisible TCL test-harness functions -- one of which
      // (`test_db_config_lookaside`, a large local lookup table) hit the
      // identical `maximum recursion depth` Lean elaboration failure the array-
      // member cap was built for. Same fix, same cap, applied here for the first
      // time now that a real corpus function has actually exercised it.
      candidates.filter { case (_, n) => n <= maxBoxableArraySize }
        .filter { case (nm, _) => nameSafelyBoxable(nm, wholeObjectAddressOk = false) }
    }
    // `009-reduce-remaining-holes-4`: struct TYPE DECLS collected once here (a
    // plain local `val`, not a `var` -- nothing outside this block needs it),
    // reused by BOTH `boxedStructs` below and `boxedStructArrayMembers` just
    // after it, so a struct's member list is only ever read from the CPG once
    // per candidate name.
    val structCandidateDecls: Map[String, TypeDecl] =
      if (!cppFile || moduleScope) Map.empty else (m.local.l ++ m.parameter.l).flatMap { l =>
        val (name, isParam, ty) = l match {
          case ll: Local             => (ll.name, false, localTypes.get(ll.name))
          case pp: MethodParameterIn => (pp.name, true, localTypes.get(pp.name))
          case _                     => ("", false, None)
        }
        ty.filter(_ => !inlineStructFields.contains(name)).filter(isClassType).flatMap(structTypeDeclOf).map { td =>
          // `009-reduce-remaining-holes-4`: a PARAMETER (struct passed BY VALUE)
          // with an array-typed member is excluded here, unlike a LOCAL -- a
          // local's own prologue always starts EVERY member (array or scalar)
          // from `unit`, exactly `boxedArrays`' own established convention for
          // an uninitialized local array; a parameter, though, carries REAL
          // incoming field values that must be preserved (`aggPrologues`' own
          // `seedFrom` mechanism, this session's seventeenth push), and this
          // first version does not attempt to copy an incoming array MEMBER's
          // own elements one at a time -- only its SCALAR members. Boxing a
          // parameter whose struct has an array member anyway would silently
          // replace that member's real incoming contents with `unit` the
          // moment the box is built, exactly the class of silent wrongness
          // this file exists to refuse; simply not boxing that name at all (it
          // keeps its existing hole) is the safe, honest alternative.
          val hasArrayMember = isParam && td.member.l.exists(mm => arraySizeOf(mm.typeFullName, m.filename).isDefined)
          (localName(name), hasArrayMember, td)
        }
      }.filterNot(_._2).map { case (nm, _, td) => nm -> td }.toMap
    // This is C/C++ aggregate storage, not reference-language object storage.
    // Applying it to Python classes discarded constructors and alias writes.
    boxedStructs = if (!cppFile || moduleScope) Map.empty else {
      val candidates = structCandidateDecls.map { case (nm, td) => nm -> td.member.l.map(_.name) } ++
        inlineStructFields.map { case (nm, fields) => localName(nm) -> fields.map(_._1) }
      candidates.filter { case (nm, _) => nameSafelyBoxable(nm, wholeObjectAddressOk = true) }
    }
    // `009-reduce-remaining-holes-4`: for each boxed struct NAME (locals only,
    // per `structCandidateDecls`' own parameter exclusion above), its array-
    // typed members and their resolved sizes -- consulted by `aggPrologues`
    // (to nest a real, unit-filled sub-array box for that member instead of a
    // bare `unit`) and by the new `&s.arr[i]`/`&p->arr[i]` address-of case in
    // `callExpr` and `ptrIrefNames`, below. A member whose OWN size cannot be
    // resolved (a `sizeof`, a VLA, a macro not in this file's table) is simply
    // absent from this map, and `&s.thatMember[i]` keeps its existing hole --
    // exactly `boxedArrays`' own precedent for a local array of unknown size.
    boxedStructArrayMembers = if (!cppFile || moduleScope) Map.empty else
      structCandidateDecls.filter { case (nm, _) => boxedStructs.contains(nm) }
        .map { case (nm, td) =>
          nm -> td.member.l.flatMap(mm => arraySizeOf(mm.typeFullName, m.filename).map(mm.name -> _)).toMap
        }
        .filter { case (_, arrMembers) => arrMembers.nonEmpty }
    val staticsHere = if (moduleScope) Nil else cStatics(m)
    cStaticInitIds = staticsHere.flatMap(_.initIds).toSet
    val cGlobalAggregates = if (moduleScope || !globalTableLoaded) Nil
      else m.ast.isIdentifier.l.filter(cGlobalRef).map(_.name).distinct.filter(cGlobalUsable)
        .flatMap(n => cGlobalShape(n).map(n -> _)) ++
        staticsHere.flatMap(s => s.value.map { case (_, v) => s.name -> v })
    val cGlobalArrays = cGlobalAggregates.collect { case (n, v) if v(0).str == "array" => n -> v(1).arr.size }
    val cGlobalStructs = cGlobalAggregates.collect { case (n, v) if v(0).str == "struct" => n -> v(1).arr.toList }
    boxedArrays = boxedArrays ++ cGlobalArrays
    boxedStructs = boxedStructs ++ cGlobalStructs.map { case (n, fs) => n -> fs.map(_.apply(0).str) }
    boxedStructArrayMembers = boxedStructArrayMembers ++ cGlobalStructs.map { case (n, fs) =>
      n -> fs.collect { case f if f(1)(0).str == "array" => f(0).str -> f(1)(1).arr.size }.toMap
    }.filter(_._2.nonEmpty)
    // `010-reach-90pct-hole-free`: `t = knownAllocator(len);` -- see
    // `ptrIrefAllocNames`'s own doc comment for the full reasoning. Requires
    // EXACTLY one bare assignment to `t` anywhere in the method, the same
    // single-assignment discipline `ptrIrefNames`'s own cases just below use
    // (and for the identical reason: a name reassigned in mutually exclusive
    // branches to two DIFFERENT allocator calls could legitimately hold either
    // buffer, which this file's own established precedent -- `sqlite3PagerOpen`'s
    // `zPathname`, `strCursorParams`'s own local computation -- already treats as
    // disqualifying rather than guessed past).
    //
    // `010-reach-90pct-hole-free`: EXCLUDES a name ever used as the RECEIVER of a
    // field access (`t->f`/`t.f`) anywhere in the method -- live-caught regression,
    // this push: SQLite's OWN allocator functions (`sqlite3DbMallocZero`,
    // `sqlite3_malloc64`, ...) are used for BOTH shapes this table cannot tell
    // apart from the call site alone -- a byte buffer walked with a pointer
    // (`sqlite3VdbeMemTranslate`'s own `zOut`, this push's real target) AND a
    // brand-new STRUCT (`sqlite3SelectNew`'s own `pNew = sqlite3DbMallocZero(db,
    // sizeof(*pNew)); pNew->pLeft = ...;` -- confirmed live, several `*New`/`*Dup`
    // constructors follow exactly this idiom). Treating the second shape as a
    // byte-array (`Val.iref _ (.idx 0)`) is a genuine semantic mismatch with its
    // OWN later `pNew->field` accesses, which need `.fld` selectors, not `.idx`
    // ones -- regressed `op:sizeOf:object`/`op:addressOf:field:pointer` on exactly
    // these functions before this guard existed. A name used BOTH ways (unseen so
    // far) would be excluded too, correctly: this mechanism only ever targets the
    // pure byte-array-walk idiom, never struct allocation, which the EXISTING
    // `boxedStructs`/`structCandidateDecls` machinery already owns.
    //
    // `010-reach-90pct-hole-free`: ALSO requires `t`'s own DECLARED type to be a
    // byte/char pointer shape (`isCStringType`) -- a SECOND, live-caught
    // regression after the field-access guard above: `sqlite3SelectNew`'s own
    // `pSrc = sqlite3DbMallocZero(pParse->db, SZ_SRCLIST_1);` allocates an EMPTY
    // `SrcList` struct (a real "zero tables" sentinel, sized by a macro summing
    // several `sizeof`s) that is NEVER field-accessed in THIS function at all --
    // it is immediately handed off whole (`pNew->pSrc = pSrc;`) for some OTHER
    // function to eventually field-access. The within-this-function field-access
    // guard cannot see that far, and treating `pSrc` as a byte array anyway would
    // not just mis-count a hole here -- it would hand a LATER field read on
    // `pNew->pSrc` a `Val.iref` backed by an integer-indexed `Obj`, which
    // `Sel.fld` lookups silently miss to `.unit`, a genuine SILENT-WRONG-ANSWER
    // risk, not merely an honest hole, if that later access ever happened to
    // resolve enough to run. The type check closes this categorically rather
    // than chasing more escape shapes one at a time: every real target for this
    // mechanism (`sqlite3VdbeMemTranslate`'s `zOut`/`z`, `charFunc`'s `zOut`, the
    // whole `malloc`-a-buffer-walk-it-with-a-pointer idiom this push exists for)
    // is declared `char*`/`u8*`/`unsigned char*`, never a named struct pointer --
    // SQLite's own convention already draws exactly the line this mechanism
    // needs, more reliably than any local usage heuristic could.
    ptrIrefAllocNames = if (moduleScope) Map.empty else {
      val fieldAccessReceivers = m.body.ast.isCall.filter(c => fieldOps.contains(callName(c))).l
        .flatMap(c => kidsOf(c).headOption.flatMap(rawLocalOrParamName)).map(localName).toSet
      val assigns = m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
      val assignCounts = assigns.flatMap { a =>
        kidsOf(a) match { case (t: Identifier) :: _ :: Nil => Some(t.name); case _ => None }
      }.groupBy(identity).view.mapValues(_.size).toMap
      assigns.flatMap { a =>
        kidsOf(a) match {
          case List(t: Identifier, call: Call)
              if assignCounts.getOrElse(t.name, 0) == 1 && knownAllocators.contains(callName(call)) &&
                 !fieldAccessReceivers.contains(localName(t.name)) &&
                 localTypes.get(t.name).exists(isCStringType) =>
            kidsOf(call).lift(knownAllocators(callName(call))).map(lenArg => localName(t.name) -> lenArg)
          case _ => None
        }
      }.toMap
    }
    // `006-reduce-remaining-holes`, Story 5: plain pointer locals PROVABLY, for
    // their whole lifetime, holding an interior pointer VALUE -- `p = &a[i]`,
    // `p = &s.f`, `p = a` (array-to-pointer decay), a bare copy of an already-
    // tracked name, or pointer arithmetic on an already-tracked base.
    //
    // `010-reach-90pct-hole-free`: REPLACES the earlier "exactly ONE qualifying
    // assignment total, of ONE specific shape, or the name doesn't count at
    // all" discipline with "EVERY assignment anywhere in the method must
    // independently qualify" -- confirmed live via direct corpus sampling that
    // the old single-assignment rule was rejecting a real, common, and
    // perfectly SAFE idiom outright: SQLite's own recurring `Type **pp`
    // linked-list walk (`pp = &pParse->pRename; ...; pp = &(*pp)->pNext;`,
    // sampled directly in `renameTokenFind`, `renameColumnTokenNext`,
    // `clearAllSharedCacheTableLocks`, `unixShmUnmap`, `findReusableFd`,
    // `sqlite3_backup_finish` -- six functions matching the identical shape).
    // Reassigning the same name to a DIFFERENT interior pointer partway through
    // a function is exactly as safe as assigning it once: `applyBinop`'s own
    // same-object-checked `Val.iref` arithmetic and `derefIref`'s own
    // address-only resolution (both predating this push, Story 5) never cared
    // WHICH heap object `p` happens to hold at a given moment, only that it
    // always holds SOME `Val.iref` -- the "exactly one assignment" restriction
    // was never load-bearing for soundness, only an artifact of how this
    // mechanism happened to be built incrementally, shape by shape.
    //
    // Also NEWLY recognizes pointer arithmetic on an already-tracked base
    // (`t = pCell + 4;`, `t = pCell + pPage->childPtrSize;`, both sampled
    // directly in `cellSizePtr`/`btreeParseCellPtrIndex`) as an interior-
    // pointer-producing shape in its own right -- `basePtr + n` denotes an
    // interior pointer into the SAME object `basePtr` does, exactly the
    // reasoning `arithOperandIsPointerShaped` already relies on for a CAST
    // operand elsewhere in this file, applied here to a NAME's own defining
    // assignment instead. Subtraction only admits the base on the LEFT
    // (`n - p` is not valid C pointer arithmetic), and the OTHER operand is
    // confirmed NOT itself pointer-shaped -- so a genuine pointer DIFFERENCE
    // (`pA - pB`, an INTEGER in C, not a new pointer) can never be mistaken
    // for one.
    //
    // Any assignment that is NEITHER a self-sufficient shape NOR a dependency
    // on another (soon-to-be-)tracked name disqualifies the WHOLE name,
    // PERMANENTLY -- fail-closed, matching this file's own established
    // convention (and the exact hardening `bareCopies`'s own single-assignment
    // rule, now folded into this same fixed point, was originally built for):
    // confirmed live, `osLocaltime`'s own `pX` is assigned `localtime(t)` in
    // one branch, `pTm` in another, and a bare `0` (NULL) in a third -- mixing
    // a null literal with real pointer derivations is a genuine soundness
    // risk (a name this file trusts to always be `Val.iref` must never
    // actually be able to hold C's `NULL` at runtime), so the DISQUALIFYING
    // classification below rejects it outright the moment ANY one assignment
    // doesn't match a recognized shape, not merely skipping that one
    // occurrence.
    ptrIrefNames = {
      // `None`: this assignment disqualifies its target NAME from `ptrIrefNames`
      // entirely (a null/zero literal, an arbitrary external call, or any other
      // shape this file has no interior-pointer representation for).
      // `Some(None)`: self-sufficient -- needs no OTHER name's own eligibility.
      // `Some(Some(srcName))`: sound PROVIDED `srcName` is (or becomes, in the
      // SAME fixed point below) itself `ptrIrefNames`-tracked.
      def classifyIrefAssignRhs(rhs: AstNode): Option[Option[String]] = rhs match {
        case c: Call if callName(c) == "<operator>.addressOf" =>
          kidsOf(c) match {
            case List(operand)
                if boxedArrayIndexOperand(operand).isDefined ||
                   boxedStructFieldOperand(operand).isDefined ||
                   pointerStructFieldOperand(operand).isDefined ||
                   boxedStructArrayIndexOperand(operand).isDefined ||
                   pointerStructArrayIndexOperand(operand).isDefined =>
              Some(None)
            case _ => None
          }
        case src: Identifier if boxedArrays.contains(localName(src.name)) =>
          Some(None)
        case c: Call if callName(c) == "<operator>.addition" =>
          kidsOf(c) match {
            case List(a, b) =>
              val aName = rawLocalOrParamName(a).map(localName)
              val bName = rawLocalOrParamName(b).map(localName)
              if (aName.isDefined && !isPointerType(staticTypeOf(b))) Some(aName)
              else if (bName.isDefined && !isPointerType(staticTypeOf(a))) Some(bName)
              else None
            case _ => None
          }
        case c: Call if callName(c) == "<operator>.subtraction" =>
          kidsOf(c) match {
            case List(a, b) =>
              val aName = rawLocalOrParamName(a).map(localName)
              if (aName.isDefined && !isPointerType(staticTypeOf(b))) Some(aName) else None
            case _ => None
          }
        // A C chained assignment (`t = (inner = expr);`) -- `t` copies whatever
        // name `inner`'s own assignment binds, exactly like a bare copy.
        case inner: Call if callName(inner) == "<operator>.assignment" =>
          kidsOf(inner) match {
            case List(innerLhs: Identifier, _) => Some(Some(localName(innerLhs.name)))
            case _ => None
          }
        case src: Identifier => Some(Some(localName(src.name)))
        case _ => None
      }

      val assignsByName: Map[String, List[AstNode]] =
        m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
          .flatMap(a => kidsOf(a) match {
            case List(t: Identifier, rhs) => Some(localName(t.name) -> rhs)
            case _ => None
          })
          .groupBy(_._1).view.mapValues(_.map(_._2)).toMap

      val classified: Map[String, List[Option[Option[String]]]] =
        assignsByName.view.mapValues(_.map(classifyIrefAssignRhs)).toMap

      val disqualified: Set[String] =
        classified.collect { case (nm, cs) if cs.exists(_.isEmpty) => nm }.toSet

      // `007-reduce-remaining-holes-2`: parameters of THIS method verified, across
      // the whole program (`closedIrefOutParam`), to always receive the address of
      // an element/field of a boxed array/struct -- the cross-function counterpart
      // to the local-only shapes above. Seeded into `tracked` from the START (not
      // unioned in afterward) so a local's bare-copy-of-a-parameter or arithmetic-
      // on-a-parameter can depend on it within the SAME fixed point below.
      //
      // `010-reach-90pct-hole-free`: ALSO trusts `wideClosedIrefParam` -- the
      // whole-program, cross-pass counterpart that additionally accepts a
      // call-site argument that is itself an ALREADY-tracked name in the
      // CALLING method (not only a literal `&expr`) -- see that function's own
      // doc comment for the full argument and why this needs multiple `emit`
      // passes over the whole program to converge.
      // `010-reach-90pct-hole-free`: ALSO trusts `closedIrefOutParamViaVtableTransitive`
      // -- the vtable-dispatch counterpart, for a parameter reached ONLY through
      // an indirect call via a struct field (`pPage->xCellSize(pPage, ...)`),
      // never a direct name `closedIrefOutParam`'s own call-site search could
      // ever find. See that lazy val's own doc comment for the full argument.
      val paramTracked: Set[String] =
        m.parameter.l
          .filter(p => (closedIrefOutParam(m, p.index) ||
                        closedIrefOutParamsTransitive.contains((m.fullName, p.index)) ||
                        wideClosedIrefParam(m, p.index) ||
                        closedIrefOutParamViaVtableTransitive.contains((mangledFullName(m.fullName), p.index))) &&
                       !boxedLocals.contains(localName(p.name)))
          .map(p => localName(p.name)).toSet

      var tracked: Set[String] = paramTracked ++ ptrIrefAllocNames.keySet ++
        classified.collect {
          case (nm, cs) if !disqualified(nm) && cs.forall(_.exists(_.isEmpty)) => nm
        }.toSet

      // Bounded fixed point (matches this file's own "bounded rather than
      // recursive" convention elsewhere, `closedOutParamsTransitive`/
      // `strCursorParams`'s own local computation) for the `DependsOn` chains --
      // a bare copy's or arithmetic base's own source name may itself only
      // become tracked during THIS same round. Skipped entirely for the
      // synthetic `<global>` module-initializer pseudo-method (`moduleScope`),
      // matching the ORIGINAL bare-copy mechanism's own scope restriction --
      // untested territory for whole-program initializer analysis, left as-is.
      if (!moduleScope) {
        for (_ <- 1 to 4) {
          val newlyQualified = classified.collect {
            case (nm, cs) if !disqualified(nm) && !tracked(nm) &&
                             cs.forall(c => c.exists(dep => dep.isEmpty || tracked(dep.get))) => nm
          }.toSet
          tracked = tracked ++ newlyQualified
        }
      }
      tracked
    }
    // `010-reach-90pct-hole-free`: record THIS method's own just-computed
    // `ptrIrefNames` into the whole-program map `wideClosedIrefParam` reads --
    // see `irefNamesByMethod`'s own doc comment for why this is the one `var`
    // in this file deliberately NOT reset between `emit` calls.
    irefNamesByMethod = irefNamesByMethod.updated(m.fullName, ptrIrefNames)
    // `009-reduce-remaining-holes-4`: `const char *` parameters eligible for
    // byte-cursor tracking -- see `strCursorParams`'s own doc comment. Restricted to
    // an actual `char*`/`char[]`-typed parameter (`isCString`) so this can never fire
    // on an ordinary pointer already served by `ptrIrefNames`/`closedOutParams` above.
    strCursorParams = (if (moduleScope) Nil else m.parameter.l)
      .filter(p => isCString(p) && strCursorEligible(m, p.name))
      .map(p => localName(p.name)).toSet
    // `009-reduce-remaining-holes-4`: LOCAL variables, generalizing the mechanism
    // above beyond parameters -- SQLite's own extremely common `char *zTail = zStr +
    // 10;` / `char *p = q;` idiom (209 candidates measured across 173 methods on
    // this session's own bounded local corpus). A local cannot get the unconditional
    // function-entry prologue parameters get (it has no value until its own defining
    // assignment runs), so instead its `$off` is seeded AT that one assignment
    // (`assignTo`'s own new matching case, below) -- which is exactly why a local
    // additionally needs its RHS shape checked here, via `cursorBaseAndOffset`, and
    // not just the occurrence-accounting `strCursorEligible` already requires: unlike
    // a parameter (already bound to a value the moment the method starts), a local's
    // OWN single write is the one place that must independently produce BOTH halves
    // of the pair (`p`'s string binding and `p$off`'s starting offset), so an RHS
    // shape this cannot translate that way must disqualify the whole local, not just
    // fall back to an ordinary (silently `$off`-less) assignment. Computed as a
    // SECOND assignment to the same `var` (not merged into one filter above) so that
    // `cursorBaseAndOffset`'s own "bare cursor identifier" / "cursor +/- int" cases
    // can see this method's already-qualified PARAMETER cursors (`zTail = zStr + 10`,
    // `zStr` a parameter) via the interim value of `strCursorParams` set just above --
    // a local defined off ANOTHER newly-qualifying LOCAL cursor is out of scope (no
    // fixed-point iteration here), which only means fewer locals qualify, never a
    // wrong translation of one that does.
    // `009-reduce-remaining-holes-4`: `isCStringType(l.typeFullName)`, NOT
    // `isCString(l)` -- `nodeType`/`staticTypeOf` have no case for a raw `Local`
    // DECLARATION node (only for a body-level Identifier/Call/... reference to
    // one), so `isCString(l)` silently fell through to `direct = ""`, matching
    // nothing, and disqualified every local candidate outright. Confirmed live:
    // `zTail`'s own `typeFullName` reads `char*` correctly; `isCString(zTail)`
    // (the Local node) read `false`. `l.typeFullName` is exactly what
    // `localTypes` (this method's name-keyed type map, populated from
    // `m.local.l` two lines below this whole block in `emit`) already holds for
    // this same name, so this is not a new type-recovery path, just reading the
    // one field a `Local` node already carries directly.
    //
    // `010-reach-90pct-hole-free`: hardened after a real, live-confirmed
    // regression. The original version of the assignment-count filter used
    // `.find` (the FIRST bare assignment to `l.name`, matched against its own
    // RHS shape) rather than requiring exactly one -- so a local reassigned in
    // different branches (`if (...) { zPathname = dup(...); } else {
    // zPathname = malloc(...); zPathname[0] = 0; }`, confirmed live in
    // `sqlite3PagerOpen`) could qualify off whichever assignment the
    // traversal happened to see first.
    //
    // An additional "no index/field WRITE through `l.name` anywhere in the
    // method" guard was ALSO tried here and reverted: live-confirmed to
    // regress real, already-correctly-translating functions
    // (`defragmentPage` and others) whose own field-access-seeded cursor
    // (`data = pPage->aData;`) is ALSO written through by index elsewhere
    // (`data[hdr+7] = 0;`) without that ever being unsound in practice --
    // `assignTo`'s own index-assignment dispatch does not route an
    // index-write through `strCursorParams`'s read-only machinery at all
    // (a `Val.str` write was never reachable through that path to begin
    // with), so the extra guard was excluding real, already-safe cases for
    // a risk that does not exist for THIS shape. `bareAssignsToName.size
    // == 1` alone is what the counterexample above actually needed.
    //
    // `010-reach-90pct-hole-free`: the SINGLE round this used to run (adding
    // every newly-qualified local ONCE, using only the PARAMETER cursors
    // already known) could not see a local seeded from ANOTHER local cursor
    // (`pEnd = &pIter[8];`, `pIter` itself a local seeded from parameter
    // `pCell`) -- `pIter` is never visible to `pEnd`'s own eligibility check
    // within one round, because `strCursorParams` (the mutable var read
    // inside `cursorBaseAndOffset`) is not updated until the WHOLE
    // filter/map/toSet expression finishes, regardless of `m.local.l`'s own
    // iteration order. Confirmed live in `btreeParseCellPtr`-style functions
    // (SQLite's own extremely common two-tier "pIter walks from pCell,
    // pEnd bounds pIter" idiom). Fixed with a small BOUNDED number of
    // rounds (matching this file's own "bounded rather than recursive"
    // precedent elsewhere, `closedOutParamsTransitive`), each adding
    // whichever NOT-YET-qualified candidates now resolve given the PREVIOUS
    // round's growed membership -- a genuine chain is never more than a
    // couple of hops deep, and a candidate that still doesn't resolve after
    // the round bound simply stays excluded, never guessed into membership.
    val localCandidates = (if (moduleScope) Nil else m.local.l)
      .filter(l => isCStringType(l.typeFullName) && strCursorEligible(m, l.name, allowDefiningAssign = true))
      .filter { l =>
        m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
          .count(c => kidsOf(c) match { case (i: Identifier) :: _ :: Nil => i.name == l.name; case _ => false }) == 1
      }
    val candidateRhs: Map[String, AstNode] = localCandidates.flatMap { l =>
      m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
        .find(c => kidsOf(c) match { case (i: Identifier) :: _ :: Nil => i.name == l.name; case _ => false })
        .flatMap(a => kidsOf(a) match { case _ :: rhs :: Nil => Some(rhs); case _ => None })
        .map(rhs => localName(l.name) -> rhs)
    }.toMap
    // Spec 011 W2: a local whose one definition points INTO a boxed local array or an
    // allocated buffer (`char *p = buf;`, `p = buf + 3`, `p = &buf[i]`, `p = malloc(n)`)
    // is an interior pointer, stepped and compared with `ptrAdd`/`ptrCmp` (research
    // §31). As a cursor it was a guaranteed run-time hole: `strByte` reads only strings.
    def intoBoxedStorage(n: AstNode): Boolean = n match {
      case c: Call if callName(c) == "<operator>.cast" && kidsOf(c).size == 2 => intoBoxedStorage(kidsOf(c)(1))
      case i: Identifier => boxedArrays.contains(localName(i.name)) || ptrIrefNames.contains(localName(i.name))
      case c: Call if Set("<operator>.addition", "<operator>.subtraction").contains(callName(c)) =>
        kidsOf(c).headOption.exists(intoBoxedStorage)
      case c: Call if callName(c) == "<operator>.addressOf" && kidsOf(c).size == 1 =>
        asIndex(kidsOf(c).head).exists(p => intoBoxedStorage(p._1))
      case _ => false
    }
    val boxedStorageLocals = candidateRhs.collect {
      case (nm, rhs) if intoBoxedStorage(rhs) || ptrIrefNames.contains(nm) || ptrIrefAllocNames.contains(nm) => nm
    }.toSet
    for (_ <- 1 to 4) {
      val newlyQualified = candidateRhs.collect {
        case (nm, rhs) if !strCursorParams.contains(nm) && !boxedStorageLocals.contains(nm) &&
                          cursorBaseAndOffset(rhs).isDefined => nm
      }.toSet
      strCursorParams = strCursorParams ++ newlyQualified
    }
    // `010-reach-90pct-hole-free` US4: `strCursorBase`, populated now that
    // `strCursorParams` has its FULL final membership (params ++ locals) --
    // a parameter is its own base; a local's base is `cursorBaseAndOffset`'s
    // own resolved base object for its one defining assignment, when that
    // object is a plain `{"k":"name","v":X}` (the only shape two cursors'
    // `$off`s can be soundly compared through).
    // `010-reach-90pct-hole-free`: a local whose OWN `cursorBaseAndOffset` base is
    // NOT a `{"k":"name",...}` shape -- a call-seeded cursor (`z =
    // sqlite3_value_text(...);`, base = `expr(call)`, a `{"k":"call",...}` shape)
    // or a field-seeded one (`data = pPage->aData;`, base = `expr(fieldAccess)`)
    // -- used to get NO entry in `strCursorBaseRaw` at all: the `flatMap` below
    // silently dropped it the moment the base's own shape wasn't literally a NAME
    // reference to some OTHER tracked cursor. Live-confirmed root cause of
    // `lengthFunc`'s own `z - z0` still holing DESPITE `z0`'s base correctly
    // resolving to `"z"` (`z0 = z;`, the bare-already-tracked-cursor-RHS case) --
    // `z` itself, the cursor `z0` was copied FROM, had no base entry to compare
    // `z0`'s resolved `"z"` against, so the same-base check saw `Some("z") ==
    // None` and correctly (given the missing entry) refused to trust it, exactly
    // as if `z` and `z0` were unrelated. But `z` is EXACTLY as sound a base as any
    // PARAMETER's own self-identity just above: a call-seeded/field-seeded local
    // names a FRESH, independent buffer at the moment of its OWN defining
    // assignment, so it is its own base by the same reasoning a parameter is.
    // Confirmed this is the DOMINANT remaining `cstr:*` shape on the real corpus
    // (live-sampled: `charFunc`, `sqlite3UtfSelfTest`, `sqlite3VdbeMemTranslate`,
    // `sqlite3_create_filename`, and many more all follow the identical
    // "call-seeded local + a second local/param copied from it" pattern) --
    // NOT the span/pair-PARAMETER whole-program case originally suspected;
    // diagnosis (real corpus call-site sampling of `sqlite3DbSpanDup` and
    // similar) found those chains bottom out in the Lemon-generated parser,
    // outside this corpus's own parsed scope, undermining that avenue instead.
    // Restricted to falling back ONLY when a base WAS resolved but its shape
    // wasn't a name (`.map` on an already-`Some` result) -- a local whose RHS
    // never resolves to any cursor base at all (`cursorBaseAndOffset(rhs)` itself
    // `None`) is unaffected, exactly as before.
    val strCursorBaseRaw = (if (moduleScope) Nil else m.parameter.l)
      .filter(p => strCursorParams.contains(localName(p.name)))
      .map(p => localName(p.name) -> localName(p.name)).toMap ++
      (if (moduleScope) Nil else m.local.l)
        .filter(l => strCursorParams.contains(localName(l.name)))
        .flatMap { l =>
          m.body.ast.isCall.filter(c => callName(c) == "<operator>.assignment").l
            .find(c => kidsOf(c) match { case (i: Identifier) :: _ :: Nil => i.name == l.name; case _ => false })
            .flatMap(a => kidsOf(a) match {
              case _ :: rhs :: Nil => cursorBaseAndOffset(rhs)
              case _ => None
            })
            .map { case (base, _) =>
              val nameShapeBase = for { k <- base.value.get("k") if k.str == "name"
                                         v <- base.value.get("v") } yield v.str
              localName(l.name) -> nameShapeBase.getOrElse(localName(l.name))
            }
        }.toMap
    // `010-reach-90pct-hole-free`: `strCursorBaseRaw` is not transitively
    // resolved -- a local seeded from ANOTHER local cursor (`pEnd = &pIter[8];`,
    // `pIter` itself seeded from parameter `pCell`) maps to that local's own
    // NAME ("pIter"), not to the ultimate root ("pCell") `pIter`'s own entry
    // resolves to. Two same-base cursors both chained this way would then
    // compare "pIter" against "pCell" and wrongly fail the same-base check at
    // the comparison site, even though both genuinely trace back to the same
    // object. Resolved here with a small BOUNDED number of rounds (matching
    // this file's own "bounded rather than recursive" precedent elsewhere,
    // `closedOutParamsTransitive`) rather than a true fixed point: a real
    // forwarding chain here is never more than a couple of hops deep, and a
    // cycle (which cannot arise from a real defining-assignment chain, since
    // each hop is a DIFFERENT name's own single assignment) would simply stop
    // resolving further after the round bound, never loop.
    strCursorBase = {
      var m2 = strCursorBaseRaw
      for (_ <- 1 to 4) m2 = m2.map { case (k, v) => k -> m2.getOrElse(v, v) }
      m2
    }
    // `010-reach-90pct-hole-free`: unify any of THIS method's OWN parameter pairs
    // that `closedSpanPairs` (its own doc comment has the full reasoning) has
    // whole-program-verified as always receiving the same underlying buffer --
    // exactly as if one had been derived from the other within a single
    // function's own body, the only difference being WHERE the proof lives
    // (across every call site, not this function's own statements). The lower
    // parameter index is the arbitrary but consistent canonical representative;
    // any prior self-identity entry for either name (both already have one, from
    // the parameter self-identity map just above) is overwritten, not merged --
    // there is nothing to reconcile, a parameter's only prior entry was always
    // itself.
    if (!moduleScope) {
      val paramNameByIdx = m.parameter.l.map(p => p.index -> localName(p.name)).toMap
      for {
        i <- paramNameByIdx.keys.toList.sorted
        j <- paramNameByIdx.keys.toList.sorted
        if i < j && closedSpanPairs.contains((m.fullName, i, j))
        nameI <- paramNameByIdx.get(i)
        nameJ <- paramNameByIdx.get(j)
      } {
        strCursorBase = strCursorBase + (nameI -> nameI) + (nameJ -> nameI)
      }
    }
    val body0 = if (isModule && cFile(m.filename) && globalTableLoaded) cGlobalInit(m.filename)
                else methodBody(m)
    // `003-box-address-taken-locals`: allocate every boxed local's/parameter's cell
    // exactly once, unconditionally, before the translated body's first real
    // statement runs -- for a parameter, reboxing the plain incoming value; for a
    // local, starting from `unit` (Core's existing answer for an unassigned local
    // read before its first write, boxed or not). This is deliberately UNCONDITIONAL
    // rather than inserted "at the declaration/first assignment": a declaration
    // without an initializer, first written inside an `if`/`else`, has no single
    // textual "first binding" that dominates every other write and read, and boxing
    // only one branch would leave the other reading/writing an unboxed name that
    // every other reference in the function now expects to be a `Val.ref` -- exactly
    // the silent-wrong failure Constitution Principle III forbids. An unconditional
    // prologue sidesteps the question entirely: the box exists before ANY branch of
    // the body can run, for every control-flow shape, not just the straight-line one.
    val boxedParamNames = m.parameter.l.map(_.name).filter(boxedLocals.contains).toSet
    val prologues: List[ujson.Obj] = boxedLocals.toList.sorted.map { nm =>
      val init = if (boxedParamNames.contains(nm)) boxRef(nm) else ujson.Obj("k" -> "unit")
      ujson.Obj("k" -> "assign", "x" -> nm, "e" -> ujson.Obj("k" -> "boxNew", "e" -> init))
    }
    // `006-reduce-remaining-holes`, Story 5: the same unconditional-prologue
    // discipline as `boxedLocals` above, extended to arrays/structs -- every
    // field starts `unit` (Core's own "unassigned local" convention; `003`'s own
    // precedent for a boxed LOCAL with no incoming value) UNLESS `seedFrom` names
    // a PARAMETER, in which case each field is seeded by READING it off the
    // parameter's own CURRENT (still pre-rebind) incoming value instead --
    // `009-reduce-remaining-holes-4`'s own extension of `boxedStructs` to
    // parameters (see its doc comment) needs this: a struct passed BY VALUE
    // already carries real field values from the caller, and seeding `unit`
    // would silently discard them, the aggregate counterpart of the EXACT
    // `boxRef(nm)`-vs-`unit` choice `prologues` (the SCALAR case, just above)
    // already makes for a boxed scalar parameter. Safe for the identical reason
    // that one is: `assign`'s own RHS is evaluated (reading `nm`'s OLD,
    // still-unboxed binding via ordinary `Expr.field`) BEFORE the rebind to the
    // new box takes effect, so there is no chicken-and-egg ordering problem.
    // `009-reduce-remaining-holes-4`: `arrayMembers` -- a member NAME present here
    // is itself array-typed (`boxedStructArrayMembers`, this struct's own entry)
    // and gets a NESTED, unit-filled sub-array box (`boxedArrays`' own exact
    // convention for a local array, recursively) instead of a bare `unit`/
    // `seedFrom`-read value. Never combined with a non-empty `seedFrom` in
    // practice -- `structCandidateDecls`' own population (`emit`) excludes any
    // PARAMETER whose struct has an array member in the first place -- but kept
    // as two independent, composable parameters rather than assuming that
    // exclusion here too, so a future caller supplying both does not silently
    // pick the wrong one.
    // `010-reach-90pct-hole-free` US1/US5: a plain, unit-filled numeric-range
    // box (`boxedArrays`' own local-array shape, and `boxedStructArrayMembers`'
    // nested array-member shape below -- both always call `boxFieldsExpr` with
    // no `seedFrom` and keys `"0".."n-1"`, never any other pattern in
    // practice) renders as a COMPUTED Lean list (`List.range n |>.map ...`)
    // instead of `boxFieldsExpr`'s own literal-pair-list rendering below --
    // a Lean term of CONSTANT size regardless of `n`, avoiding the
    // elaboration-recursion-depth wall a literal list of N pairs hits at
    // real buffer sizes. See `maxBoxableArraySize`'s own doc comment for the
    // live experiment that confirmed this (`ArrayRepExperiment.lean`) and
    // `render_lean.py`'s `"boxFieldsRange"` case for the emitted Lean syntax.
    // Evaluates to EXACTLY the same `List (Expr × Expr)` value `boxFieldsExpr`
    // would have built by unrolling -- `Expr.boxFields` itself, and every
    // semantics/proof consuming it (`evalPairs`, `sizeP`, `holesP`), is
    // completely unchanged; only how the ARGUMENT is spelled as Lean source
    // text differs. */
    def boxRangeExpr(n: Int): ujson.Obj = ujson.Obj("k" -> "boxFieldsRange", "n" -> n)

    def boxFieldsExpr(keys: List[String], seedFrom: Option[String] = None,
                       arrayMembers: Map[String, Int] = Map.empty): ujson.Obj =
      ujson.Obj("k" -> "boxFields", "fields" -> ujson.Arr.from(
        keys.map { k =>
          val v: ujson.Value = arrayMembers.get(k) match {
            case Some(n) => boxRangeExpr(n)
            case None =>
              seedFrom.map(nm => ujson.Obj("k" -> "field", "a" -> ujson.Obj("k" -> "name", "v" -> nm), "f" -> k))
                .getOrElse(ujson.Obj("k" -> "unit"))
          }
          ujson.Arr(ujson.Str(k), v)
        }))
    val boxedStructParamNames = m.parameter.l.map(_.name).map(localName).filter(boxedStructs.contains).toSet
    val aggPrologues: List[ujson.Obj] =
      boxedArrays.toList.filterNot(a => cGlobalArrays.exists(_._1 == a._1)).sortBy(_._1).map { case (nm, n) =>
        // Spec 011 W2: record the element size (`Expr.tagElem`) so element-typed pointer
        // arithmetic can check it at run time; untagged when the element size is unknown.
        val elemSize = localTypes.get(nm).map(bareType).collect { case arrayShape(elem, _) => elem }
          .orElse(localTypes.get(nm).map(bareType).filter(_.contains("[")).map(t => t.take(t.indexOf('['))))
          .flatMap(sizeofBytes)
        val alloc = elemSize match {
          case Some(sz) if plainCFile => ujson.Obj("k" -> "tagElem", "a" -> boxRangeExpr(n), "size" -> sz)
          case _ => boxRangeExpr(n)
        }
        ujson.Obj("k" -> "assign", "x" -> nm, "e" -> alloc)
      } ++
      boxedStructs.toList.filterNot(a => cGlobalStructs.exists(_._1 == a._1)).sortBy(_._1).map { case (nm, members) =>
        val seedFrom = if (boxedStructParamNames.contains(nm)) Some(nm) else None
        val arrayMembers = boxedStructArrayMembers.getOrElse(nm, Map.empty)
        ujson.Obj("k" -> "assign", "x" -> nm, "e" -> boxFieldsExpr(members, seedFrom, arrayMembers))
      }
    // `009-reduce-remaining-holes-4`: every byte-cursor parameter's own offset local
    // starts at `0` -- `z` itself is the incoming parameter binding already, needing
    // no re-init of its own, exactly like `ptrIrefNames`'s own parameters above.
    val strCursorPrologues: List[ujson.Obj] = strCursorParams.toList.sorted.map { nm =>
      ujson.Obj("k" -> "assign", "x" -> (nm + "$off"), "e" -> ujson.Obj("k" -> "int", "v" -> 0))
    }
    val allPrologues = prologues ++ aggPrologues ++ strCursorPrologues
    val translatedBody = if (allPrologues.isEmpty) body0 else seqOf(allPrologues :+ body0)
    val signed = pythonSignatureGap(m).map(label => seqOf(List(holeS(label), translatedBody)))
      .getOrElse(translatedBody)
    val body = if (staticsHere.isEmpty) signed else cStaticRewrite(staticsHere, signed)
    cStaticInitIds = Set.empty
    moduleScope = false
    localTypes = Map.empty
    inlineStructFields = Map.empty
    genuineLocalNames = Set.empty
    valueReceivers = Set.empty
    ptrReceivers = Set.empty
    currentClass = None
    declaredGlobals = Set.empty
    boundMethods = Map.empty
    attrsOf = Map.empty
    boxedLocals = Set.empty
    capturedBoxes = Set.empty
    ptrAliases = Map.empty
    closedOutParams = Set.empty
    fnPtrVars = Map.empty
    boxedArrays = Map.empty
    boxedStructs = Map.empty
    boxedStructArrayMembers = Map.empty
    ptrIrefNames = Set.empty
    ptrIrefAllocNames = Map.empty
    strCursorParams = Set.empty
    strCursorBase = Map.empty
    // `self` is stripped ONLY for a method of a class, where `applyFunc` binds the
    // receiver itself. A MODULE-LEVEL function whose first parameter happens to be named
    // `self` is not a method and its `self` is an ordinary positional: cachetools defines
    // `def methodkey(self, *args, **kwargs)` at file scope, and stripping it made Core
    // compute `hashkey(10, -4)` where CPython computes `hashkey(-4)`. That was 5 of the
    // remaining divergences, and it read as a `_HashedTuple` shape problem rather than a
    // missing parameter.
    // `astParentType` is not `TYPE_DECL` for pythonsrc methods -- using it strips nothing
    // and changes 140 functions. The reliable signal is the one this file already computes:
    // `classNames` holds every real `class` statement, so a function is a method exactly
    // when the segment before its own name is one of them. Split on `:<module>.` first --
    // the filename itself contains dots (`__init__.py`).
    val qualSegs = exportName(m).split(":<module>\\.").lastOption
                     .map(_.split('.').toList).getOrElse(Nil)
    val legacyMethodDecl =
      qualSegs.length >= 2 && classNames.contains(qualSegs(qualSegs.length - 2))
    // The raw body of a decorated method is the FUNCTION OBJECT the decorators receive:
    // its `self` is an ordinary first parameter, bound by whoever calls it (the wrapper,
    // or the bound method a stored function yields), never injected by Core.
    val rawDecorated = pyFile && decoratedApplied.contains(m.fullName)
    val isMethodDecl = if (rawDecorated) false else if (pyFile) pythonSignatureInfo(m)
      .map(_("isMethod").bool).getOrElse(legacyMethodDecl) else legacyMethodDecl
    // A `@classmethod` receives the CLASS as its first positional. Core passes it that
    // way (`Func.isClassMethod` at every `.mcall` site), so the receiving parameter --
    // `cls`, by convention, but any name -- stays in the signature instead of being
    // stripped and re-injected under `self` the way an instance receiver is.
    val isClassMethodDecl = pyFile && pythonSignatureInfo(m)
      .exists(_.obj.get("classMethod").exists(_.bool))
    val ps = m.parameter.l.sortBy(_.index)
               .filterNot(p => isMethodDecl && !isClassMethodDecl && p.name == "self")
               // c2cpg represents f(void) with an unnamed void parameter. It
               // declares zero arguments; keeping it invents a required value.
               .filterNot(p => cppFile && p.name.isEmpty && p.typeFullName.trim == "void")
    val stars = ps.map(p => p.name -> paramStars(p, m.filename)).toMap
    val obj = ujson.Obj(
      "name"   -> exportName(m),
      "file"   -> m.filename,
      "sourceName" -> m.name,
      "paramTypes" -> ujson.Arr.from(ps.filterNot(p => (cppFile || jsLikeFile) && p.name == "this").map(_.typeFullName)),
      "returnType" -> currentReturnType,
      "paramIntegerTypes" -> ujson.Arr.from(ps.filterNot(p => (cppFile || jsLikeFile) && p.name == "this")
        .map(p => primitiveInt(p.typeFullName).getOrElse(""))),
      "returnIntegerType" -> primitiveInt(currentReturnType).getOrElse(""),
      // `ps` is already sorted and self-filtered (needed for `*args`/`**kwargs`
      // detection). `this` leaves the list for the same reason `self` does: `applyFunc`
      // binds the receiver itself, under the name the body now uses.
      // JavaScript: jssrc2cpg keeps `this` as parameter 0 of EVERY function; it leaves
      // for the same reason C++'s does, and `namedCallReceiver` stops re-supplying it.
      "params" -> ujson.Arr.from(ps.map(_.name).filterNot(x => (cppFile || jsLikeFile) && x == "this")),
      "body"   -> body
    )
    if (pyFile && !isModule) pythonSignatureInfo(m).foreach { signature =>
      signature.obj.get("generator").filter(_ != ujson.Null).foreach { meta =>
        obj("generator") = meta
      }
    }
    // Builtin bases ride on the module *initializer* entry — the function that runs the
    // file's `class` statements — rather than on the methods, so that a builtin-based
    // class with no methods at all is still recorded. The key is optional and absent when
    // empty, which is what keeps every existing AST byte-identical.
    if (isModule) {
      val cb = classBasesByFile.getOrElse(m.filename, Map.empty)
      if (cb.nonEmpty) {
        val qualifiedBases = classByFullName.toList.collect {
          case (owner, short) if owner.startsWith(m.filename + ":<module>.") && cb.contains(short) =>
            owner -> cb(short)
        }
        obj("classBases") = ujson.Obj.from((cb.toList ++ qualifiedBases).sortBy(_._1).map { case (k, v) =>
          k -> (ujson.Str(v): ujson.Value)
        })
      }
      // `@property` pairs ride on the module initializer for the same reason the bases
      // do, and the renderer aggregates them into `Program.properties`. Source metadata
      // is authoritative here: the frontend does not preserve decorators reliably.
      if (pyFile) pythonHandlers(m.filename).foreach { info =>
        val declarations = classDeclarations(m.filename + ":<module>")
        if (declarations.nonEmpty) obj("classDeclarations") = ujson.Arr.from(declarations)
        val pairs = info("propertyPairs").arr
        if (pairs.nonEmpty) obj("classProperties") = ujson.Arr.from(pairs.toList)
        // The corpus's exception classes, for `Program.excClasses` -- computed once over
        // the whole CPG, so every initializer carries the same list and the renderer
        // deduplicates.
        val exc = corpusExceptionClasses(excBasesOf(info))
        if (exc.nonEmpty) obj("exceptionClasses") = ujson.Arr.from(exc.map(n => ujson.Str(n): ujson.Value))
      }
    }
    // Emitted only when present, so an AST with no variadic parameters renders exactly
    // as it did before this existed.
    //
    // PYTHON ONLY. `paramStars` is gated on `.py`, but `isVariadic` is not: C and C++
    // set it for `...`, and C varargs are NOT Python varargs. `void V8_Fatal(char*, ...)`
    // was being marked `vararg`, which tells `bindParams` to pack surplus arguments into
    // a `Val.tuple` under Python's calling convention -- a silent mistranslation of every
    // printf-style function in V8. C's `...` has no calling convention Core models: the
    // callee reads it through `va_arg`, which is not translated. So the field is not
    // emitted at all for non-Python, and such a call keeps whatever hole it already had.
    if (pyFile) {
      ps.find(p => stars(p.name) == 1 || (stars(p.name) == 0 && p.isVariadic))
        .foreach(p => obj("vararg") = p.name)
      ps.find(p => stars(p.name) == 2).foreach(p => obj("kwarg") = p.name)
      def refuseBinding(label: String): Unit = {
        obj("vararg") = "<unmodelled-signature-args>"
        obj("kwarg") = "<unmodelled-signature-keywords>"
        obj("body") = holeS(label)
      }
      if (!isModule && pythonSignatureGap(m).nonEmpty)
        refuseBinding(pythonSignatureGap(m).get)
      else if (!isModule) pythonSignatureInfo(m).foreach { signature =>
        val sourceParams = signature("parameters").arr.map(_.str)
          .filterNot(p => isMethodDecl && !isClassMethodDecl && p == "self").toSet
        val exportedParams = ps.map(_.name).toSet
        // `def f(self, **kw)`: receiver stripping removes `self` from the signature Core
        // checks, so `o.f(self=1)` -- a TypeError in CPython, "multiple values for
        // argument 'self'" -- would land in `**kw` silently. This used to hole the whole
        // definition (`call:python-receiver-signature`, 11 functions in cachetools, every
        // one a `def f(self, *args, **kwargs)`). Now the receiver's NAME travels in the
        // signature (`receiverName`) and `kwargsRejected` refuses the keyword. Not when
        // `self` is positional-only: `def f(self, /, **kw)` really does put `self=1` in
        // `kw`, and nothing needs refusing.
        val receiverKeywordShadow = isMethodDecl && !isClassMethodDecl &&
          obj.value.contains("kwarg") &&
          !signature("positionalOnly").arr.contains(ujson.Str("self"))
        // `decorated` is already false for a sole `@property` (the extractor treats it
        // like `@staticmethod`: a directive with no residue). The getter is then an
        // ordinary method with `self` stripped, which is exactly how `evalExpr` applies
        // it when a field read dispatches to it.
        // A decorator the PROGRAM defines is applied at definition time -- Language
        // Reference §8.7: `@f def g` is `g = f(g)` -- in the defining scope, and this
        // body is the raw function object it receives (`decoratedApplied`). A decorator
        // from outside the program (`contextlib.contextmanager`, `functools.wraps(f)`)
        // cannot be applied here at all; it is a different gap and carries the
        // decorator's name. A class-body shape the exporter cannot apply is refused
        // under its own `decorator:class-body:*` name.
        val decoratorGap: Option[String] =
          if (rawDecorated) None
          else pythonExternalDecorator(signature).map(d => "decorator:external:" + d)
            .orElse(signature.obj.get("decoratorRefusal").filter(_ != ujson.Null).map(_.str))
            .orElse(Some("call:python-decorator-binding"))
        val overloadStub = signature.obj.get("overloadStub").exists(_.bool)
        val bindingGap =
          // The receiver-shape checks are about an INSTANCE receiver that Core injects
          // under `self`. A classmethod injects nothing -- its receiver is an ordinary
          // first positional -- so `firstPositional` being `cls` is the expected shape,
          // not a gap, and the keyword-collector collision cannot arise.
          if (overloadStub) None
          else if (signature("decorated").bool && decoratorGap.nonEmpty) decoratorGap
          else if (isMethodDecl && !isClassMethodDecl &&
              signature("firstPositional") != ujson.Str("self"))
            Some("call:python-receiver-signature")
          else if (signature("privateParameters").bool) Some("call:python-private-parameters")
          else if (sourceParams != exportedParams) Some("call:python-signature-shape")
          else None
        if (overloadStub) {
          // `typing.overload` at run time: the name is bound to a dummy that accepts any
          // arguments and raises `NotImplementedError`; the following un-decorated
          // definition rebinds the name (docs.python.org/3/library/typing.html#typing.overload).
          // Permissive collectors, so no arity check answers before the raise does.
          obj("vararg") = "<overload-stub-args>"
          obj("kwarg") = "<overload-stub-keywords>"
          obj("body") = ujson.Obj("k" -> "raise", "e" -> ujson.Obj("k" -> "unop",
            "op" -> "py:exception:NotImplementedError",
            "a" -> ujson.Obj("k" -> "tupleE", "items" -> ujson.Arr())))
        } else if (bindingGap.nonEmpty) {
          // Core injects an ordinary receiver under `self`. Other receiver names,
          // absent/keyword-only receivers and descriptor/decorator binding need
          // their own semantics. Permissive collectors ensure that
          // argument rejection cannot run before the explicit gap and produce a
          // wrong TypeError for a call the native callable would accept. The same
          // boundary protects decorated functions and private-parameter mangling.
          refuseBinding(bindingGap.get)
        } else {
          // Literal defaults ride along with the rest of the signature. `defaults` (the
          // boolean) is false exactly when every default was a literal, which is what
          // kept `pythonSignatureGap` from holing this definition; anything else has
          // already been refused above, so an entry here can only be a literal.
          // A dotted default (`keys.hashkey`) becomes a function reference, but only
          // when the program contains EXACTLY ONE method whose full name ends with it.
          // Two classes defining `__getitem__` make the source text ambiguous, and
          // picking one would be a silent wrong answer; an unresolved or ambiguous name
          // drops the whole signature back to the `call:python-defaults` hole below,
          // because binding some defaults and skipping others is worse than binding none.
          def resolveDotted(path: String): Option[String] = {
            def unique(sfx: String): Option[String] = {
              val ms = methodByName.keys.filter(_.endsWith(sfx)).toList
              if (ms.size == 1) Some(ms.head) else None
            }
            // `Cache.__getitem__` matches `...:<module>.Cache.__getitem__` directly.
            // `keys.hashkey` does not: the module is a FILE in the full name
            // (`cachetools/keys.py:<module>.hashkey`), so the qualifier is dropped and
            // the bare attribute is matched instead -- still requiring exactly one
            // method in the whole program to match, so an ambiguous name holes.
            unique("." + path).orElse(unique("." + path.split('.').last))
          }
          var defaultsUnresolved = false
          val literalDefaults: ujson.Value = signature.obj.get("defaultValues") match {
            case Some(v) =>
              val kept = v.arr.filter(d => exportedParams.contains(d.arr(0).str)).toList
              ujson.Arr.from(kept.map { d =>
                val value = d.arr(1)
                if (value.obj.get("k").exists(_.str == "dotted"))
                  resolveDotted(value("v").str) match {
                    case Some(full) =>
                      ujson.Arr(d.arr(0), ujson.Obj("k" -> "fnref", "v" -> full))
                    // `timer=time.monotonic`: an attribute of an imported module, so the
                    // binding exists and its value is something Core cannot model. That
                    // is what `absentModule`'s opaque marker already says, and it says it
                    // the same way -- the name binds, and every USE of it (a call, an
                    // attribute read) holes LOCALLY. Holing the whole signature instead
                    // would take out every other default in it, including the literals.
                    case None if value.obj.get("moduleBase").exists(_.bool) =>
                      ujson.Arr(d.arr(0), externalModule(value("v").str, "external"))
                    case None => defaultsUnresolved = true; d
                  }
                else d
              })
            case None => ujson.Arr()
          }
          // A class-attribute default (`default=__marker`) is not a value `bindParams`
          // can seed: it is on the heap, and `applyFunc` reads it from the globals frame
          // under `<classattr>Class.attr`. It travels in its own field, as
          // `(parameter, class, mangled attribute)`, and is excluded from `defaults`.
          val isClassAttr = (d: ujson.Value) => d.arr(1).obj.get("k").exists(_.str == "classAttr")
          val classAttrDefaults: ujson.Value = ujson.Arr.from(
            literalDefaults.arr.filter(isClassAttr).map { d =>
              ujson.Arr(d.arr(0), d.arr(1)("cls"), d.arr(1)("attr"))
            }.toList)
          val valueDefaults: ujson.Value = ujson.Arr.from(literalDefaults.arr.filterNot(isClassAttr).toList)
          if (defaultsUnresolved) refuseBinding("call:python-defaults")
          else obj("pythonSignature") = ujson.Obj.from(
            List("positionalOnly", "keywordOnly", "required").map { key =>
              key -> ujson.Arr.from(signature(key).arr.filter(v => exportedParams.contains(v.str)))
            } ++ List("isMethod" -> (if (rawDecorated) ujson.False else signature("isMethod"))) ++
              (if (isClassMethodDecl) List("receiverKind" -> ujson.Str("class")) else Nil) ++
              (if (receiverKeywordShadow) List("receiverName" -> ujson.Str("self")) else Nil) ++
              (if (valueDefaults.arr.nonEmpty) List("defaults" -> valueDefaults) else Nil) ++
              (if (classAttrDefaults.arr.nonEmpty) List("classAttrDefaults" -> classAttrDefaults) else Nil))
        }
      }
    }
    if (pyFile) {
      // Keep allocation identity qualified even when another module or enclosing
      // class uses the same short name. Runtime lexical captures remain separate.
      val mod = m.filename + ":<module>"
      val scope = exportName(m).stripPrefix(mod + ".")
      val pending = collection.mutable.ArrayBuffer[ujson.Value](obj("body"))
      while (pending.nonEmpty) {
        pending.remove(pending.length - 1) match {
          case value: ujson.Obj =>
            if (value.obj.get("k").exists(_.str == "alloc"))
              value.obj.get("cls").foreach { cls =>
                classIdentity(mod, scope + ".<body>", cls.str, allocation = true) match {
                  case Some(name) => value("cls") = name
                  case None if !cls.str.startsWith("<") &&
                      !Set("object", "list", "dict", "tuple", "str", "int", "float", "bool", "set").contains(cls.str) =>
                    val reason = "class-construction:unresolved-lexical-identity:" + cls.str
                    // ujson's mutable LinkedHashMap inherits a clear() that
                    // removes keys while traversing its live Java iterator.
                    // Snapshot the keys before replacing this node with a gap.
                    value.obj.keys.toList.foreach(key => value.obj.remove(key))
                    value("k") = "hole"
                    value("label") = reason
                  case _ => ()
                }
              }
            pending ++= value.obj.values
          case value: ujson.Arr => pending ++= value.arr
          case _ => ()
        }
      }
      obj.obj.get("pythonSignature").foreach { signature =>
        signature.obj.get("classAttrDefaults").foreach { defaults =>
          defaults.arr.foreach { item =>
            classIdentity(mod, scope, item.arr(1).str).foreach(name => item.arr(1) = ujson.Str(name))
          }
        }
      }
    }
    // The raw body of an applied decorator, and the source entry that forwards to the
    // decorated binding (see `decoratedApplied`). The entry is auxiliary: it is not a
    // second source function in the coverage population.
    if (pyFile && !isModule && decoratedApplied.contains(m.fullName)) {
      obj("undecoratedOf") = mangledFullName(m.fullName)
      decoratedBinding(m).foreach(b => obj("decoratedEntries") = ujson.Arr(decoratedEntry(m, b)))
    }
    obj
  }

  // `<metaClassCallHandler>` joins the list §24 left it off. It is generated *per class*
  // and its body is `cls.__init__(<fakeNew>(...))` — the allocation Joern already models
  // at every real construction site — so it is neither user code nor reachable from user
  // code. Counting it inflated both the denominator and the hole-free numerator; excluding
  // it removes padding, not coverage, and the numbers below separate the two.
  //
  // `009-reduce-remaining-holes-4`: `<clinit>` joins the list for the same reason, on a C
  // corpus this time rather than a C++ one -- confirmed live, this session, to be a
  // per-TYPE-DECLARATION synthetic pseudo-method Joern's C frontend generates for a
  // struct/union carrying an array-shaped member (`Bitvec.u.<clinit>:Bitvec.u()`,
  // `CellArray.<clinit>:CellArray()`, ...), never called from anywhere and never itself
  // calling anything -- there is no user code here, only the frontend's own bookkeeping,
  // and the same "inflated both sides" argument applies (61 corpus-wide).
  val synthetic = List("<metaClassAdapter>", "<metaClassCallHandler>",
                       "<global>", "<body>", "<fakeNew>", "<clinit>")

  /** Joern can represent a prototype or macro declaration as a non-external
    * method with a nonempty synthetic block but no AST children. Exclude that
    * shape only when the method's source has no opening brace. A real function
    * whose conditional body the frontend could not parse must remain a hole;
    * Linux __sw_hweight64 demonstrated why the child count alone is unsafe.
    * Truly empty {} bodies remain ordinary, empty functions. */
  def isBodylessDeclaration(m: Method): Boolean =
    m.astChildren.l.collectFirst { case b: Block => b } match {
      case Some(b) => b.astChildren.isEmpty && stripBlockCode(b.code).nonEmpty && !m.code.contains("{")
      case None    => false
    }

  val candidateMethods = cpg.method.isExternal(false)
    .whereNot(_.nameExact("<module>", "<global>"))
    .l.filterNot(m => synthetic.exists(m.fullName.contains))
  val excludedDeclarations = candidateMethods.filter(isBodylessDeclaration)
  val methods = candidateMethods.filterNot(isBodylessDeclaration).take(maxMethods)

  // The file-level pseudo-method. It was previously excluded outright, which meant every
  // module-level constant, class and `def` was an unresolvable free name — the single
  // biggest contributor to the call-closure gap. It is now exported as an *initializer*:
  // a zero-argument function whose body is a run of `setGlobal`s establishing the
  // module-level frame. `<global>` is the C frontend's spelling of the same thing.
  val moduleMethods = cpg.method.isExternal(false)
    .l.filter(m => m.name == "<module>" || m.name == "<global>")
    .filterNot(m => m.fullName.contains("<includes>"))
    .sortBy(_.fullName)

  // `010-reach-90pct-hole-free`: `wideClosedIrefParam` needs to see ANOTHER
  // method's own already-tracked names (`irefNamesByMethod`) to decide whether
  // THIS method's parameter may be trusted -- a genuine whole-program, mutual
  // dependency (method A's parameter eligibility can depend on method B's own
  // local eligibility, which can depend on method C's parameter eligibility,
  // ...), not something one pass over the methods in any fixed order can
  // resolve on its own. Rather than restructuring `emit`'s own per-method
  // computation into two separate phases (setup vs. translation) so a
  // standalone whole-program analysis could run BEFORE any real translation
  // -- a materially larger and riskier change, since `boxedArrays`/
  // `boxedLocals`/`localTypes`/... are themselves a long CASCADE of per-method
  // state each `emit` call builds up progressively -- this instead runs the
  // ENTIRE `emit` pass over every method multiple times, throwing away the
  // JSON output of every pass but the last. `irefNamesByMethod` is the one
  // `var` in this file that is NEVER reset between calls (see its own doc
  // comment), so each priming pass's `ptrIrefNames` results become visible to
  // every OTHER method's `wideClosedIrefParam` check on the NEXT pass --
  // `irefNamesByMethod` only ever GROWS across passes (a wider parameter seed
  // can only ADD tracked names within a method, per `classifyIrefAssignRhs`'s
  // own monotonicity -- its disqualification set depends solely on that
  // method's OWN assignment shapes, never on the seed), so repeated passes
  // converge toward the same fixed point a genuine whole-program analysis
  // would compute directly. Bounded at 2 priming passes (3 total, including
  // the real one) -- matches this file's own established "bounded rather than
  // recursive/unbounded" convention (`closedOutParamsTransitive`'s own 8-round
  // bound, `ptrIrefNames`'s own 4-round bound), sized for the call-chain
  // depths actually observed in this idiom (live-sampled: overwhelmingly a
  // single hop -- a leaf helper's own parameter, called by several higher-level
  // functions passing their own already-simple local variable) rather than an
  // unbounded fixed point this file has no established precedent for at
  // whole-program scale. Every priming pass's own diagnostic side effects
  // (`metaElided`/`useElided`'s own counters, `freshExprVTemp`'s synthesized
  // flag names) are harmless to repeat: the former are cosmetic console counts
  // only, and the latter needs only PER-RUN uniqueness, which a monotonically
  // increasing counter still guarantees regardless of its starting value.
  // `010-reach-90pct-hole-free`: `closedIrefOutParamViaVtableTransitive`
  // recomputed once at the START of each pass (its own doc comment has the
  // full reasoning for why it cannot be a `lazy val`) -- using whatever
  // `irefNamesByMethod` the PREVIOUS pass finished with, the same "one round
  // behind, converges over repeated passes" discipline `wideClosedIrefParam`
  // itself already accepts implicitly by reading `irefNamesByMethod` live.
  private def primeAnalysis(): Unit = {
    for (_ <- 1 to 2) {
      closedIrefOutParamViaVtableTransitive = computeClosedIrefOutParamViaVtableTransitive()
      methods.foreach(emit(_, false))
      moduleMethods.foreach(emit(_, true))
    }
  }

  // Module bodies run in import-dependency order (`importEdges`, recorded by the priming
  // passes above and by this one): a module runs before every module that imports from
  // it, so a `from a import X` field read finds the value `a`'s body bound. Depth-first
  // from the sorted list; a module on a cycle keeps its place, as Python's own cyclic
  // import would read whatever `a` has bound so far. C `<global>` scopes have no edges.
  private def emitInitializers(): List[ujson.Obj] = {
    val byName = moduleMethods.map(m => m.fullName -> m).toMap
    val ordered = collection.mutable.ArrayBuffer.empty[Method]
    val state = collection.mutable.HashMap.empty[String, Int]   // 1 = visiting, 2 = done
    def visit(name: String): Unit = state.get(name) match {
      case Some(_) => ()
      case None =>
        state(name) = 1
        importEdges.getOrElse(name, Nil).foreach(dep => if (byName.contains(dep)) visit(dep))
        state(name) = 2
        byName.get(name).foreach(ordered += _)
    }
    moduleMethods.foreach(m => visit(m.fullName))
    ordered.toList.map(emit(_, true))
  }
  /** Serialize one run after the ordered analysis and emission phases finish. */
  def run(out: String): Unit = {
    primeAnalysis()
    closedIrefOutParamViaVtableTransitive = computeClosedIrefOutParamViaVtableTransitive()
    val funcs = methods.map(emit(_, false))
    val inits = emitInitializers()
    // The module objects are built **before** any module body runs, so an `import` at the
    // top of a module reads a module object that already exists. `render_lean.py` keeps AST
    // order when it collects `moduleInits`, so placing this entry first here is what puts
    // it first there.
    val all   = funcs ++ moduleObjectsInit.toList ++ inits

    // `writeJson` (not `ujson.write`) for the same reason `seqOf`/`moduleObjectsInit` are
    // now iterative: this is the single call that walks the whole exported tree, including
    // any long "seq" chain either of them built, and `ujson.write` recurses once per
    // nesting level to do it (research.md item 1). `indent = 1` is byte-identical to
    // today's output (verified) and kept whenever nothing long enough to matter was built;
    // past `seqChainCompactThreshold`, `indent = 1`'s whitespace is quadratic in output
    // size (confirmed empirically: pretty-printing a 100,000-deep chain this way
    // OutOfMemoryErrors regardless of stack safety), so compact (`indent = -1`) is used
    // instead -- valid here per data-model.md, since a run that crosses this threshold
    // never produced byte-identical (or any) output before this fix.
    // Streamed to the file, never held as one string: a whole-program export does not fit.
    val jsonIndent =
      if (maxSeqChainLen >= seqChainCompactThreshold || all.size >= compactEntryThreshold) -1 else 1
    val writer = java.nio.file.Files.newBufferedWriter(
      os.Path(out, os.pwd).toNIO, java.nio.charset.StandardCharsets.UTF_8)
    try writeJson(ujson.Arr.from(all), jsonIndent, writer) finally writer.close()

    val doc = ujson.Arr.from(all)
    val metadata = ujson.Obj(
      "candidateMethods" -> candidateMethods.size,
      "exportedFunctions" -> funcs.size,
      "moduleInitializers" -> inits.size,
      "truncatedByMethodLimit" -> (candidateMethods.size - excludedDeclarations.size > maxMethods),
      "excludedDeclarations" -> ujson.Arr.from(excludedDeclarations.map { m =>
        ujson.Obj("name" -> m.fullName, "file" -> m.filename,
                  "line" -> m.lineNumber.getOrElse(0), "code" -> m.code.take(300))
      }),
      "sourceCensusComplete" -> false,
      "note" -> "CPG census only. Unparsed source functions may be absent; compiler census not available.")
    metadata("facts") = ujson.Arr.from(factsUsed)
    metadata("factsRejected") = ujson.Arr.from(factsRejected)
    metadata("sourceTreeDigest") = sourceTreeDigest.map(ujson.Str(_)).getOrElse(ujson.Null)
    metadata("factRequests") = ujson.Arr.from(factRequests.toList.map { case (kind, file, line, code) =>
      ujson.Obj("kind" -> kind, "file" -> file, "line" -> line, "code" -> code) } ++
      typeFactRequests.toList.map { case (kind, file, ty, path) =>
        ujson.Obj("kind" -> kind, "file" -> file, "type" -> ty, "path" -> path) })
    metadata("layoutDisagreements") = ujson.Arr.from(layoutDisagreements)
    metadata("layoutSiteOutcomes") = ujson.Obj.from(
      layoutSiteOutcome.values.groupBy(identity).view.mapValues(v => ujson.Num(v.size.toDouble)).toSeq.sortBy(_._1))
    os.write.over(os.Path(out + ".meta.json", os.pwd), ujson.write(metadata, indent = 2))
    println(s"data model assumed for target-sized integer types: ${dataModel.toLowerCase}"
          + (if (modelInts.isEmpty) " (UNKNOWN -- `long`/`size_t` casts are holes)" else ""))
    if (metaElided > 0) println(s"elided $metaElided kernel metadata declaration(s)")
    if (useElided > 0) println(s"elided $useElided USE(x) no-op macro(s)")
    println(s"exported ${funcs.size} functions + ${inits.size} module initializers to $out "
          + s"(${countKind(doc, "closure")} closures, ${countKind(doc, "setGlobal")} global writes)")
  }
}
