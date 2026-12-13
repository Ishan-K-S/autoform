"""Compile Joern-identified scalar entry points in their original translation units."""

from pathlib import Path
import collections
import ctypes
import hashlib
import json
import math
import os
import platform
import re
import shlex
import signal
import subprocess
import sys
import tempfile

import sandbox
import source_context

TYPES = {
    "i8": ("int8_t", ctypes.c_int8),
    "u8": ("uint8_t", ctypes.c_uint8),
    "i16": ("int16_t", ctypes.c_int16),
    "u16": ("uint16_t", ctypes.c_uint16),
    "i32": ("int32_t", ctypes.c_int32),
    "u32": ("uint32_t", ctypes.c_uint32),
    "i64": ("int64_t", ctypes.c_int64),
    "u64": ("uint64_t", ctypes.c_uint64),
}
DEFAULT_TIMEOUT = 3.0

CPP_SOURCES = (".cc", ".cpp", ".cxx")
SOURCES = (".c",) + CPP_SOURCES
CPP_HEADERS = (".hh", ".hpp", ".hxx")
# Spellings a C ABI thunk can name at global scope. A C++ entry point whose declared
# types are all spelled this way is called through a cast to its exact function type,
# which selects that one overload and rejects a non-static member function.
CPP_BUILTIN_TYPES = {
    "char",
    "signed char",
    "unsigned char",
    "short",
    "short int",
    "unsigned short",
    "unsigned short int",
    "int",
    "signed",
    "signed int",
    "unsigned",
    "unsigned int",
    "long",
    "long int",
    "unsigned long",
    "unsigned long int",
    "long long",
    "long long int",
    "unsigned long long",
    "unsigned long long int",
    "size_t",
    "ptrdiff_t",
    "intptr_t",
    "uintptr_t",
    *("%sint%d_t" % (s, w) for s in ("", "u") for w in (8, 16, 32, 64)),
}
_IDENT = r"[A-Za-z_]\w*"
_DIAGNOSTIC = re.compile(r"^(.*?):(\d+):(?:\d+:)? (?:fatal )?error: (.*)$", re.M)


CPP_TOKEN = re.compile(
    rb"^\s*(?:namespace\s+\w+\s*\{|template\s*<|class\s+\w+\s*(?:final\s*)?[:{])", re.M
)


def cpp_corpus(source):
    """A C++ corpus: no C translation unit, and either a C++ source or header or -- a
    header-only library -- a `.h` with a C++-only declaration (`namespace n {`,
    `template <`, `class C {`). Only there is a `.h` header read as C++; a C project's
    headers keep the C path's behaviour unchanged. The exporter's `cxxCorpus` is the
    same rule."""
    files = [
        p
        for p in Path(source).rglob("*")
        if p.suffix in SOURCES + CPP_HEADERS + (".h",) and p.is_file()
    ]
    suffixes = {p.suffix for p in files}
    if ".c" in suffixes:
        return False
    if suffixes & set(CPP_SOURCES + CPP_HEADERS):
        return True
    return any(CPP_TOKEN.search(p.read_bytes()) for p in files if p.suffix == ".h")


def cpp_callee(f):
    """`(qualified name, exact function type or None)` of a C++ entry point, or a
    refusal reason string.

    Joern's full name is `ns.Class.method:signature`; the scope segments become the C++
    qualification, so `double_conversion.Double.SignificandSizeForOrderOfMagnitude`
    is called as `::double_conversion::Double::SignificandSizeForOrderOfMagnitude` and
    a namespace member is never looked up unqualified at global scope. (An anonymous
    namespace is absent from the full name; its members are found through the enclosing
    namespace in the same translation unit.)"""
    name = f.get("sourceName", f["name"])
    scope = f["name"].split(":", 1)[0].split(".")[:-1]
    if "<duplicate>" in f["name"].split(":", 1)[0]:
        return "ambiguous conditional or overloaded entry point"
    if not re.fullmatch(_IDENT, name) or any(not re.fullmatch(_IDENT, s) for s in scope):
        return "source callable identity unavailable"
    qualified = "::" + "::".join(scope + [name])

    def spelled(t):
        t = " ".join(re.sub(r"\b(?:const|volatile)\b", " ", t or "").split())
        return t if t in CPP_BUILTIN_TYPES else None

    types = [spelled(t) for t in [f.get("returnType", ""), *f.get("paramTypes", [])]]
    exact = None
    if len(types) == len(f["params"]) + 1 and all(types):
        exact = "%s (*)(%s)" % (types[0], ", ".join(types[1:]) or "void")
    return qualified, exact


def _cpp_refusal(message):
    if "::*" in message or "non-static member" in message or "without object" in message:
        return "C++ non-static member function: the native oracle has no receiver to call it on"
    if "private" in message or "protected" in message:
        return "C++ member is not accessible from a thunk (private or protected)"
    return "C++ entry point thunk did not compile: " + message.strip()[:200]


class NativeExecutionError(RuntimeError):
    def __init__(self, result):
        self.result = result
        super().__init__("native execution: " + json.dumps(result, sort_keys=True))


def worker(request, timeout=None, work=None):
    """Load and invoke native code outside this process, with a parent deadline.

    This contains crashes and hangs, including constructors and descendants that
    remain in the worker's process group. The worker runs under `scripts/sandbox.py`:
    no network, writes only under `work` (default: the library's directory). It is
    not a limit on CPU or memory beyond the deadline.
    """
    timeout = DEFAULT_TIMEOUT if timeout is None else timeout
    if not isinstance(timeout, (int, float)) or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("native timeout must be positive and finite")
    work = work or Path(str(request.get("library", "."))).resolve().parent
    launch = sandbox.sandboxed(
        [sys.executable, "-I", str(Path(__file__).with_name("native_c_worker.py")), "0"], work=work
    )
    try:
        read_fd, write_fd = os.pipe()
    except OSError as exc:
        return dict(status="launch_error", detail=str(exc))
    proc = None
    try:
        try:
            argv = launch.argv[:-1] + [str(write_fd)]
            proc = subprocess.Popen(
                argv,
                env=launch.env,
                stdin=subprocess.PIPE,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                pass_fds=(write_fd,),
                start_new_session=True,
            )
        finally:
            os.close(write_fd)
        try:
            proc.communicate(json.dumps(request).encode(), timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(status="timeout", timeout_seconds=timeout)
        code = proc.returncode
        if code < 0:
            return dict(status="signal", signal=-code)
        # bubblewrap and unshare exit with 128+n when their child dies from signal n, so a
        # confined crash arrives as an exit code. Report it as the signal it was. A native
        # library that calls exit(129..159) itself is indistinguishable here and is
        # reported as a signal; the artifacts record the mechanism that did the mapping.
        if (launch.record or {}).get("mechanism") in ("bwrap", "unshare") and 128 < code < 160:
            return dict(status="signal", signal=code - 128, mapped_from_exit_code=code)
        if code:
            return dict(status="exit", exit_code=code)
        # Never wait for EOF: a native descendant may retain the pipe after its
        # parent exits. The worker response is bounded and written before exit.
        os.set_blocking(read_fd, False)
        payload = bytearray()
        while len(payload) <= 8192:
            try:
                chunk = os.read(read_fd, 8193 - len(payload))
            except BlockingIOError:
                break
            if not chunk:
                break
            payload.extend(chunk)
        try:
            result = json.loads(payload)
        except (ValueError, UnicodeError):
            return dict(status="protocol_error", detail="missing or invalid native worker result")
        if not isinstance(result, dict) or result.get("status") not in ("ok", "error"):
            return dict(status="protocol_error", detail="invalid native worker status")
        return result
    except OSError as exc:
        return dict(status="launch_error", detail=str(exc))
    finally:
        os.close(read_fd)
        if proc is not None:
            # Kill the group even after the leader exits: forked descendants must
            # not outlive a case or keep descriptors and CPU resources forever.
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            proc.wait()
            if proc.stdin is not None:
                proc.stdin.close()


class NativeFunction:
    """A library/symbol/ABI description; it never dlopens in the parent."""

    def __init__(self, path, symbol, arguments, result, work=None):
        self.path, self.symbol = str(Path(path).resolve()), symbol
        self.arguments, self.result = list(arguments), result
        self.work = str(Path(work).resolve()) if work else None
        self.argtypes = [TYPES[t][1] for t in arguments]
        self.restype = TYPES[result][1]

    def observe(self, values, repeat=1, timeout=None):
        if repeat not in (1, 2):
            raise ValueError("native repeat must be one or two")
        if len(values) != len(self.arguments) or any(
            type(v) is not int or c(v).value != v for c, v in zip(self.argtypes, values)
        ):
            return dict(
                status="input_error", detail="arguments are outside the declared integer ABI"
            )
        result = worker(
            dict(
                operation="call",
                library=self.path,
                symbol=self.symbol,
                arguments=self.arguments,
                result=self.result,
                values=list(values),
                repeat=repeat,
            ),
            timeout=timeout,
            work=self.work,
        )
        if result["status"] == "ok":
            returned = result.get("values")
            if (
                not isinstance(returned, list)
                or len(returned) != repeat
                or any(type(v) is not int or self.restype(v).value != v for v in returned)
            ):
                return dict(
                    status="protocol_error", detail="result is outside the declared integer ABI"
                )
        return result

    def __call__(self, *values):
        result = self.observe(values)
        if result["status"] != "ok":
            raise NativeExecutionError(result)
        return result["values"][0]


def identity(f):
    return f["name"], f.get("file", "")


class NativeLibrary:
    def __init__(self, context, work=None):
        self.functions = {}
        self.libraries = []
        self.skipped = {}
        self.work = str(Path(work).resolve()) if work else None
        # The sandbox record is evidence, not decoration: a reader of native-build.json
        # must see whether the code ran confined, and under which mechanism.
        confinement = sandbox.report()
        self.info = dict(
            context=context,
            units=[],
            dependencies_sha256={},
            files_attempted=0,
            files_compiled=0,
            entry_points=0,
            execution=dict(
                worker="subprocess",
                timeout_seconds=DEFAULT_TIMEOUT,
                parent_loads_library=False,
                sandbox=confinement,
                sandboxed=bool(confinement.get("enforced")),
            ),
        )

    def __call__(self, f):
        return self.functions.get(identity(f))

    def load(self, path, funcs):
        outcome = worker(
            dict(
                operation="probe",
                library=str(Path(path).resolve()),
                symbols=[symbol for _, symbol in funcs],
            ),
            work=self.work,
        )
        if outcome["status"] != "ok":
            raise NativeExecutionError(outcome)
        loaded = {}
        for f, symbol in funcs:
            fn = NativeFunction(
                path, symbol, f["paramIntegerTypes"], f["returnIntegerType"], work=self.work
            )
            loaded[identity(f)] = fn
        self.libraries.append(str(path))
        self.functions.update(loaded)


def _link_failure(diagnostics):
    """The unit compiled; only undefined external symbols stopped the link."""
    return " error:" not in diagnostics.replace("clang: error: linker", "").replace(
        "collect2: error: ld", ""
    ) and (
        "linker command failed" in diagnostics
        or "undefined reference" in diagnostics
        or "Undefined symbols" in diagnostics
        or "ld returned" in diagnostics
    )


def _compile_run(command, work):
    """Run a compiler step under `scripts/sandbox.py`: it preprocesses and parses the
    subject's sources (`#include`, `__has_include`), so it gets the worker's confinement --
    no network, writes only under `work`, which holds every output (`-o`, `-MF`) and,
    through the sandbox's TMPDIR, the compiler's scratch files. System headers stay readable.
    With `AUTOFORM_SANDBOX=off` the command runs as before."""
    return sandbox.sandboxed(command, work=work).run(capture_output=True, text=True, timeout=60)


def _cpp_admit(unit, path, lines, bindings, flags, skipped, source):
    """C++ only: syntax-check a unit's thunks before any library is built from it.

    One thunk that does not compile (a non-static member called without a receiver, a
    private member, an overload the cast does not match) would otherwise fail its whole
    translation unit, and with it every other entry point in the file. Each error the
    compiler places on a thunk's line refuses that entry point with the compiler's
    reason; the rest are checked again. Returns the admitted `(lines, bindings)`, or
    `(None, None)` for a header unit with nothing left to run (a header supplies no
    definitions another unit needs, unlike a source file)."""
    header = path.suffix not in SOURCES
    first = 2  # lines[0:2] are the two includes; thunk k is on line first + k + 1
    for _ in range(3):
        unit.write_text("\n".join(lines) + "\n")
        try:
            proc = _compile_run(
                ["c++", "-fsyntax-only", *flags, "-x", "c++", str(unit)], unit.parent
            )
        except (OSError, subprocess.TimeoutExpired):
            return lines, bindings  # the build reports it
        if proc.returncode == 0:
            return lines, bindings
        bad = {}
        for match in _DIAGNOSTIC.finditer(proc.stdout + proc.stderr):
            k = int(match.group(2)) - first - 1
            if Path(match.group(1)).resolve() == unit.resolve() and 0 <= k < len(bindings):
                bad.setdefault(k, match.group(3))
        if not bad:
            if not header:
                return lines, bindings  # the build reports the unit's own failure
            for f, _ in bindings:
                skipped[f["name"]] = "translation unit compile failed: " + str(
                    path.relative_to(source)
                )
            return None, None
        for k, message in bad.items():
            skipped[bindings[k][0]["name"]] = _cpp_refusal(message)
        keep = [k for k in range(len(bindings)) if k not in bad]
        lines = lines[:first] + [lines[first + k] for k in keep]
        bindings = [bindings[k] for k in keep]
        if header and not bindings:
            return None, None
    return lines, bindings


def compile_sources(source, funcs, work, population=None):
    """`population` (default `funcs`) is every function the exporter produced; a C++
    entry point called by name alone must be the only one of that qualified name in it."""
    source, work = Path(source).resolve(), Path(work)
    work.mkdir(parents=True, exist_ok=True)
    # dlopen caches by path, even if the file at that path was rebuilt. Reusing
    # names in one process silently executes the previous corpus's library.
    # The caller's work directory is the only tree the native code may write to; the
    # build products live in a fresh subdirectory of it.
    scratch_root = work.resolve()
    work = Path(tempfile.mkdtemp(prefix="build-", dir=work))
    context = source_context.profile(source)
    result = NativeLibrary(context, scratch_root)
    if not context["native_model_matches_host"]:
        result.info["status"] = "unsupported: target integer model differs from host ABI"
        return result
    # A real kernel compilation database describes a kernel target, not a host
    # shared-library ABI. Do not substitute a portability build for that target.
    if context["compilation_database"]:
        result.info["status"] = "unsupported: configured target requires a matching runtime adapter"
        return result
    by_file = collections.defaultdict(list)
    counts = collections.Counter((f.get("file"), f.get("sourceName", f["name"])) for f in funcs)
    # C++ only: identity is the qualified name (and, when spelled with builtin types, the
    # exact function type), not the bare source name, and a header is a translation unit
    # of its own. A C function's selection below is unchanged.
    cpp_headers = CPP_HEADERS + (
        (".h",)
        if not context["kernel_root"]
        and any(Path(f.get("file", "")).suffix == ".h" for f in funcs)
        and cpp_corpus(source)
        else ()
    )

    def callee_of(f):
        suffix = Path(f.get("file", "")).suffix
        return cpp_callee(f) if suffix in CPP_SOURCES or suffix in cpp_headers else None

    named = {identity(f): callee_of(f) for f in (population if population is not None else funcs)}
    named.update({identity(f): callee_of(f) for f in funcs if identity(f) not in named})
    by_qualified = collections.Counter(c[0] for c in named.values() if isinstance(c, tuple))
    by_exact = collections.Counter(
        (f.get("file"),) + named[identity(f)]
        for f in funcs
        if isinstance(named[identity(f)], tuple)
    )
    thunks = {}
    for idx, f in enumerate(funcs):
        path = (source / f.get("file", "")).resolve()
        name = f.get("sourceName", f["name"])
        tags = f.get("paramIntegerTypes", [])
        callee = named[identity(f)]
        if (
            not path.is_file()
            or not path.is_relative_to(source)
            or path.suffix not in SOURCES + (cpp_headers if callee else ())
        ):
            reason = "entry point is not in a source translation unit"
        elif (
            f.get("returnIntegerType") not in TYPES
            or len(tags) != len(f["params"])
            or any(t not in TYPES for t in tags)
        ):
            reason = "scalar integer ABI unavailable"
        elif isinstance(callee, str):
            reason = callee
        elif callee:
            qualified, exact = callee
            # The exact-type cast names one overload, so only a second record of the same
            # type in the same file is ambiguous; a bare qualified call resolves among
            # every overload, so it must be the only one of its name anywhere.
            if (
                by_exact[(f.get("file"), qualified, exact)] > 1
                if exact
                else by_qualified[qualified] > 1
            ):
                reason = "ambiguous conditional or overloaded entry point"
            else:
                thunks[idx] = ("static_cast<%s>(&%s)" % (exact, qualified)) if exact else qualified
                by_file[path].append((idx, f))
                continue
        elif not re.fullmatch(r"[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*", name):
            reason = "source callable identity unavailable"
        elif counts[(f.get("file"), name)] > 1:
            reason = "ambiguous conditional or overloaded entry point"
        else:
            by_file[path].append((idx, f))
            continue
        result.skipped[f["name"]] = reason
    units = []
    if not context["kernel_root"]:
        # Link dependencies even if they expose no scalar entry point (for example
        # a void helper called by an integer-valued function in another file).
        for path in source.rglob("*"):
            if path.suffix in (".c", ".cc", ".cpp", ".cxx") and path.is_file():
                by_file.setdefault(path.resolve(), [])
    flags = source_context.native_flags(context, work) + shlex.split(
        os.environ.get("AUTOFORM_CFLAGS", "")
    )
    for index, (path, members) in enumerate(sorted(by_file.items())):
        cpp = path.suffix != ".c"
        unit = work / ("unit%d" % index + (".cpp" if cpp else ".c"))
        lines = ["#include <stdint.h>", "#include " + json.dumps(str(path), ensure_ascii=False)]
        bindings = []
        for idx, f in members:
            name = f.get("sourceName", f["name"])
            symbol = "autoform_native_%d" % idx
            params = (
                ", ".join(TYPES[t][0] + " a%d" % n for n, t in enumerate(f["paramIntegerTypes"]))
                or "void"
            )
            args = ", ".join("a%d" % n for n in range(len(f["params"])))
            prefix = 'extern "C" ' if cpp else ""
            lines.append(
                "%s%s %s(%s) { return %s(%s); }"
                % (
                    prefix,
                    TYPES[f["returnIntegerType"]][0],
                    symbol,
                    params,
                    thunks.get(idx, name),
                    args,
                )
            )
            bindings.append((f, symbol))
        if any(idx in thunks for idx, _ in members):
            lines, bindings = _cpp_admit(unit, path, lines, bindings, flags, result.skipped, source)
            if lines is None:
                continue
        unit.write_text("\n".join(lines) + "\n")
        units.append((unit, path, bindings))
    result.info["files_attempted"] = len(units)
    arch = ["-arch", platform.machine()] if sys.platform == "darwin" else []
    suffix = ".dylib" if sys.platform == "darwin" else ".so"

    def build(selected, label, partners=()):
        output, deps = work / (label + suffix), work / (label + ".d")
        compiler = "c++" if any(u.suffix == ".cpp" for u, _, _ in selected) else "cc"
        inputs = [
            arg
            for u, _, _ in selected
            for arg in ("-x", "c++" if u.suffix == ".cpp" else "c", str(u))
        ]
        # Link partners are sibling sources compiled in unchanged, without wrappers:
        # they supply definitions, not entry points.
        inputs += [
            arg for p in partners for arg in ("-x", "c++" if p.suffix != ".c" else "c", str(p))
        ]
        # Linux links a shared object with undefined symbols and fails only at dlopen, which
        # is classified as a load failure, not a link failure, so the sibling retry never
        # ran there (lcm -> gcd: `undefined symbol: gcd` on CI). Make the linker reject them,
        # as Apple's linker already does, so the retry with link partners applies.
        undefined = [] if sys.platform == "darwin" else ["-Wl,--no-undefined"]
        command = [
            compiler,
            "-shared",
            "-fPIC",
            "-O0",
            *arch,
            *flags,
            *undefined,
            "-MMD",
            "-MF",
            str(deps),
            "-MT",
            "autoform",
            "-o",
            str(output),
            *inputs,
        ]
        record = dict(files=[str(p.relative_to(source)) for _, p, _ in selected], command=command)
        if partners:
            record["link_partners"] = [str(p.relative_to(source)) for p in partners]
        try:
            proc = _compile_run(command, scratch_root)
            record.update(exit_code=proc.returncode, diagnostics=proc.stdout + proc.stderr)
            if proc.returncode:
                return False, record
            if len(selected) + len(partners) > 1:
                # A shared -MF is overwritten by each translation unit. Ask for
                # the union before accepting evidence from the combined library.
                dep = _compile_run(
                    [compiler, *arch, *flags, "-MM", "-MT", "autoform", *inputs], scratch_root
                )
                if dep.returncode:
                    record.update(exit_code=dep.returncode, diagnostics=dep.stderr)
                    return False, record
                deps.write_text(dep.stdout)
            result.load(output, [binding for _, _, bs in selected for binding in bs])
            # Dependency files use Make escaping; shlex handles escaped spaces and
            # line continuations after stripping the target. Hash actual header bytes.
            if deps.exists():
                content = deps.read_text().replace("\\\n", "")
                for word in shlex.split(content.replace("autoform:", "")):
                    path = Path(word)
                    if path.is_file() and not path.is_relative_to(work):
                        result.info["dependencies_sha256"][str(path.resolve())] = hashlib.sha256(
                            path.read_bytes()
                        ).hexdigest()
            return True, record
        except NativeExecutionError as exc:
            record.update(load_result=exc.result, diagnostics=str(exc))
            return False, record
        except (OSError, AttributeError, subprocess.TimeoutExpired) as exc:
            record.update(exit_code=None, diagnostics=str(exc))
            return False, record

    # Preserve cross-file dependencies for ordinary C projects. Kernel sources
    # span mutually exclusive architectures and need per-unit portability probes.
    if units and not context["kernel_root"]:
        ok, record = build(units, "combined")
        result.info["combined_build"] = record
        if ok:
            result.info.update(
                files_compiled=len(units), entry_points=len(result.functions), status="available"
            )
            return result
    compiled, link_failed = [], []
    for index, unit in enumerate(units):
        ok, record = build([unit], "library%d" % index)
        result.info["units"].append(record)
        if ok:
            result.info["files_compiled"] += 1
            compiled.append(unit[1])
        elif record.get("exit_code") and _link_failure(record.get("diagnostics", "")):
            link_failed.append((index, unit))
        else:
            for f, _ in unit[2]:
                result.skipped[f["name"]] = "translation unit compile/load failed: " + str(
                    unit[1].relative_to(source)
                )
    # A kernel unit that compiled but did not link calls into a sibling file
    # (`lcm` -> `gcd`). Retry it with the siblings that built on their own, which
    # are exactly the definitions this portability build can already stand behind.
    # The callee's file may also have exposed no scalar entry point of its own (gcd.c
    # once gcd() carries a `for (;;)` hole: nothing in it is hole-free, so it was never
    # a unit and is not in `compiled`). Such a file is still the kernel's own source, so
    # the unit's same-directory siblings are offered as plain link partners next --
    # compiled unchanged, without wrappers, supplying definitions and nothing else.
    unit_sources = {u[1] for u in units}
    for index, unit in link_failed:
        partners = [p for p in compiled if p != unit[1]]
        siblings = sorted(
            p
            for p in unit[1].parent.glob("*.c")
            if p.is_file() and p != unit[1] and p not in unit_sources
        )
        attempts = []
        if partners:
            attempts.append(("linked%d" % index, partners))
        if siblings:
            attempts.append(("siblings%d" % index, partners + siblings))
        ok, record = False, None
        for label, chosen in attempts:
            ok, record = build([unit], label, chosen)
            if ok:
                break
        if record is not None:
            result.info["units"].append(record)
        if ok:
            result.info["files_compiled"] += 1
        else:
            for f, _ in unit[2]:
                result.skipped[f["name"]] = "translation unit link failed: " + str(
                    unit[1].relative_to(source)
                )
    result.info["entry_points"] = len(result.functions)
    result.info["status"] = (
        "available" if result.functions else "unsupported: no translation unit could be executed"
    )
    return result
