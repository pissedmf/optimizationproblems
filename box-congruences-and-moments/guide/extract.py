"""Extract project-local dependencies from Lean's full kernel declarations.

Usage from a checkout containing both projects, after building them
    python3 guide/extract.py
The scratch data live under lean/.lake. No user files are fetched.
"""
from pathlib import Path
import json
import os
import re
import subprocess
from tempfile import TemporaryDirectory

GUIDE = Path(__file__).resolve().parent
P = GUIDE.parent / "lean"
M = GUIDE.parents[1] / "modular-hyperbolas-lean"
CACHE = P / ".lake" / "proof-guide"
INDEX = CACHE / "declarations.json"
PIN = "modular-hyperbolas-lean"
REPO = "https://github.com/pissedmf/optimizationproblems"
PATHS = ["box-congruences-and-moments/lean", "modular-hyperbolas-lean"]


def lean(project, *args, extra=()):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    if extra:
        env["LEAN_PATH"] = os.pathsep.join(map(str, extra))
    print("+", project.name, "lake env lean", *args, flush=True)
    p = subprocess.run(["lake", "env", "lean", *map(str, args)], cwd=project,
                       env=env, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or re.search(r"(?mi)^.*(?:error|warning)(?:\([^)]*\))?:", p.stdout):
        raise SystemExit(p.stdout or "Lean failed")
    return p.stdout


def sources():
    modules = {"Audit": P / "Audit.lean", "Solution": P / "Solution.lean",
               "Companion": M / "Companion.lean", "HyperbolaAudit": M / "Audit.lean"}
    for cwd, name in [(P, "BoxMoments"), (M, "ModularHyperbolas")]:
        modules[name] = cwd / (name + ".lean")
        for f in sorted((cwd / name).rglob("*.lean")):
            modules[".".join(f.relative_to(cwd).with_suffix("").parts)] = f
    return modules


EXPORT = r"""
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let header := (← getEnv).header
  let project (n : Name) := (@@PREFIX@@)
  let mut names : NameSet := {}
  for i in [:header.moduleNames.size] do
    if project header.moduleNames[i]! then
      for ci in header.moduleData[i]!.constants do
        names := names.insert ci.name
  for i in [:header.moduleNames.size] do
    let m := header.moduleNames[i]!
    if !(project m) then continue
    logInfo m!"MODULE {m}"
    for ci in header.moduleData[i]!.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      let range ← findDeclarationRangesCore? ci.name
      let line := (range.map (·.selectionRange.pos.line)).getD 0
      let col := (range.map (·.selectionRange.pos.column)).getD 0
      let k := match ci with
        | .thmInfo _ => "t"
        | .defnInfo _ => "d"
        | .inductInfo _ => "i"
        | .opaqueInfo _ => "o"
        | _ => "a"
      let fmt (s : NameSet) := String.intercalate " " ((s.toList.filter names.contains).map (·.toString))
      let sig := ci.type.getUsedConstantsAsSet
      let body := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstantsAsSet
        | none => ci.getUsedConstantsAsSet
      logInfo m!"ROW|{m}|{ci.name}|{k}|{line}|{col}|{fmt sig}|{fmt body}"
"""


def export(modules):
    CACHE.mkdir(parents=True, exist_ok=True)
    lean(P, "-o", CACHE / "Audit.olean", "Audit.lean")
    # Both projects have a top-level module named Audit. Compile the
    # byte-identical standalone check under a fresh module name for this
    # joint environment. Source links always keep the original file name.
    with TemporaryDirectory(dir=CACHE) as tmp:
        src = Path(tmp) / "HyperbolaAudit.lean"
        src.write_bytes(modules["HyperbolaAudit"].read_bytes())
        lean(M, "-R", tmp, "-o", CACHE / "HyperbolaAudit.olean", src)
    other = M / ".lake" / "build" / "lib" / "lean"
    lean(M, "-o", CACHE / "Companion.olean", "Companion.lean", extra=[P / ".lake/build/lib/lean"])
    prefixes = ["BoxMoments", "ModularHyperbolas", "Audit", "Solution", "Companion", "HyperbolaAudit"]
    spec = " || ".join("(\x60" + n + ").isPrefixOf n" for n in prefixes)
    query = "module\nimport Lean.Util.FoldConsts\nimport Lean.DeclarationRange\n"
    query += "".join("import all " + n + "\n" for n in sorted(modules))
    with TemporaryDirectory(dir=CACHE) as tmp:
        target = Path(tmp) / "ProofGuide.lean"
        target.write_text(query + EXPORT.replace("@@PREFIX@@", spec), encoding="utf-8")
        data = lean(P, target, extra=[CACHE, other])
    if set(modules) != set(re.findall(r"(?m)^MODULE (\S+)$", data)):
        raise SystemExit("Missing module in Lean environment")
    (CACHE / "raw.txt").write_text(data, encoding="utf-8")
    return data


def module_path(m, f):
    return [int(M in f.parents), "Audit" if m == "HyperbolaAudit" else m]


def extract(data, modules):
    bymod = sorted(modules)
    files = [module_path(m, modules[m]) for m in bymod]
    src = {m: f.read_text(encoding="utf-8").splitlines() for m, f in modules.items()}
    all_rows, anchors = {}, {}
    kinds = re.compile(r"\b(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)\s+$")
    for line in data.splitlines():
        if not line.startswith("ROW|"):
            continue
        _, mod, name, k, n, col, typ, body = line.split("|")
        n, col = int(n), int(col)
        deps = (typ.split(), body.split())
        if name in all_rows:
            # Different imports can generate the very same equation lemma.
            if n or all_rows[name] != deps:
                raise ValueError(name)
            continue
        all_rows[name] = deps
        if not n or k == "a":
            continue
        decl = src[mod][n-1]
        if not kinds.search(decl[:col]):
            continue
        spelling = re.split(r"[\s({:]", decl[col:])[0]
        if not spelling or not name.endswith("." + spelling) and name != spelling:
            continue
        anchors[name] = (mod, n, k)
    ordered = sorted(anchors, key=lambda n: (*anchors[n][:2], n))
    idx = {x: i for i, x in enumerate(ordered)}
    mod_idx = {m: i for i, m in enumerate(bymod)}

    def frontier(root, pending):
        # Contract compiler artifacts, stopping at the next named source item.
        seen, out = {root}, set()
        todo = list(pending)
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in idx:
                out.add(idx[name])
                continue
            a, b = all_rows[name]
            todo.extend(a)
            todo.extend(b)
        return sorted(out)

    result = []
    for name in ordered:
        mod, n, k = anchors[name]
        t, b = all_rows[name]
        # The same reference can occur in a statement and in its proof.
        result.append([name, mod_idx[mod], n, k, frontier(name, t), frontier(name, b)])
    return {"modules": files, "decls": result}


def encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(",", ":"))


def main():
    modules = sources()
    result = extract(export(modules), modules)
    INDEX.write_text(encode(result) + "\n", encoding="utf-8")
    rows = result["decls"]
    print(len(result["modules"]), "modules,", len(rows), "named declarations,",
          sum(r[3] == "t" for r in rows), "proofs,",
          sum(len(set(r[4] + r[5])) for r in rows), "edges")


if __name__ == "__main__":
    main()
