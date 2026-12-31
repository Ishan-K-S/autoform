// List every zero-child BLOCK whose text is real source (not Joern's `<empty>` marker and
// not only braces/comments): the candidates for stmt:empty-ast-children (research §26).
// Output TSV: method, filename, line, column, base64(code). Used by scripts/preprocess_oracle.py.
// Run: joern --script scripts/empty_blocks.sc --param cpgPath=... --param out=blocks.tsv
import io.shiftleft.codepropertygraph.generated.nodes._
@main def exec(cpgPath: String, out: String) = {
  importCpg(cpgPath)
  def strip(code: String): String = {
    val braceless = code.trim.stripPrefix("{").stripSuffix("}").trim
    braceless.replaceAll("/\\*(?s:.*?)\\*/", "").replaceAll("//[^\n]*", "").trim
  }
  val enc = java.util.Base64.getEncoder
  val sb = new StringBuilder
  cpg.method.isExternal(false).foreach { m =>
    m.ast.isBlock.filter(b => b.astChildren.isEmpty).foreach { b =>
      val code = b.code
      if (code.trim != "<empty>" && strip(code).nonEmpty)
        sb.append(Seq(m.name, m.filename, b.lineNumber.getOrElse(-1).toString,
                      b.columnNumber.getOrElse(-1).toString,
                      enc.encodeToString(code.getBytes("UTF-8"))).mkString("\t") + "\n")
    }
  }
  better.files.File(out).write(sb.toString)
}
