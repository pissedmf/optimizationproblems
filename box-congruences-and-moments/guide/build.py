"""Rebuild the proof guide and check all its claim and declaration links.

The source for the paper-level graph is nodes.json. Lean supplies the
declaration-level graph through extract.py. The two are kept distinct.
"""
from pathlib import Path
from collections import Counter
import argparse
import json
import re

from extract import GUIDE, INDEX, M, P, PATHS, PIN, REPO, encode, sources, module_path

PAPER = GUIDE.parent / "paper"
LABELS = {
    "lean": "Lean proof",
    "conditional": "Conditional proof",
    "ref": "Published input",
    "model": "Data to supply",
    "gap": "Unfinished step",
    "limit": "Open scope",
}
HERE = "box-congruences-and-moments"


def section_lines():
    """Follow the manuscript's nested inputs in reading order."""
    seen = set()

    def read(f):
        if f in seen:
            raise ValueError(f"Duplicate or recursive input {f.name}")
        seen.add(f)
        for no, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            line = line.strip()
            if line.startswith(r"\input"):
                match = re.fullmatch(r"\\input\{sections/([\w-]+)(?:\.tex)?\}", line)
                if not match:
                    raise ValueError(f"Unknown input at {f.name}:{no}")
                yield from read(PAPER / "sections" / (match[1] + ".tex"))
            else:
                yield f.stem, no, line

    yield from read(PAPER / "BoxCongruences.tex")
    unused = set((PAPER / "sections").glob("*.tex")) - seen
    if unused:
        raise ValueError(f"Unreferenced section files {sorted(unused)}")


def claims():
    result = {}
    chapter = count = 0
    for name, no, line in section_lines():
        if re.match(r"^\\section\{", line):
            chapter += 1
            count = 0
        if re.match(r"^\\begin\{(?:lemma|example|corollary|theorem|proposition|definition)\}", line):
            count += 1
            key = f"{chapter}.{count}"
            assert key not in result and r"\label{" in line, (name, no, key)
            result[key] = [name, no, re.search(r"\\label\{([^}]+)\}", line)[1]]
    return result


def proof_ref():
    """Use the same Lean revision as the manuscript for every declaration link."""
    source = (PAPER / "BoxCongruences.tex").read_text(encoding="utf-8")
    pattern = re.escape(REPO + "/tree/") + r"([a-f0-9]{40}|" + re.escape(PIN) + r")/"
    refs = re.findall(pattern + re.escape(HERE) + r"/(?:lean|guide)\}", source)
    if len(refs) != 2 or refs[0] != refs[1]:
        raise ValueError("Expected matching proof and guide revisions in BoxCongruences.tex")
    return refs[0]


def source(data, row):
    source_id, mod = data["modules"][row[1]]
    return PATHS[source_id] + "/" + mod.replace(".", "/") + ".lean#L" + str(row[2])


def validate(graph, nodes, paper):
    dec = graph["decls"]
    index = {r[0]: j for j, r in enumerate(dec)}
    assert len(index) == len(dec)
    src = sources()
    assert graph["modules"] == [module_path(m, src[m]) for m in sorted(src)]
    texts = [src[m].read_text(encoding="utf-8").splitlines() for m in sorted(src)]
    for j, (name, mod, line, kind, sig, body) in enumerate(dec):
        assert 0 <= mod < len(graph["modules"]) and line > 0
        assert kind in {"d", "i", "t", "o"}
        for z in sig + body:
            assert 0 <= z < len(dec) and z != j, name
        s = texts[mod][line-1]
        assert name.split(".")[-1] in s, (name, s)
    by_id = {n["id"]: n for n in nodes}
    assert len(by_id) == len(nodes)
    active, done, anchors = set(), set(), set()

    def visit(key):
        if key in done:
            return
        assert key not in active, ("cycle", key)
        active.add(key)
        n = by_id[key]
        assert n["status"] in LABELS
        assert n["status"] in ("ref", "limit") or n["lean"], key
        if n["status"] == "ref":
            assert n["url"].startswith("https://")
        if n["status"] in ("lean", "conditional"):
            assert any(dec[index[a]][3] == "t" for a in n["lean"]), key
        assert len(n["deps"]) == len(set(n["deps"])) and len(n["detail"]) > 30
        for a in n["lean"]:
            assert a in index, ("unknown declaration", key, a)
            anchors.add(a)
        for dep in n["deps"]:
            visit(dep)
        active.remove(key)
        done.add(key)

    for key in by_id:
        visit(key)
    numbered = [n["key"] for n in nodes if re.fullmatch(r"\d+\.\d+", n["key"])]
    assert len(numbered) == len(set(numbered))
    assert set(numbered) == set(paper), set(numbered) ^ set(paper)
    audited = {a for a in index if a.startswith(("Audit.", "BoxCongruences.")) and not ".test_period" in a}
    assert audited <= anchors, sorted(audited - anchors)
    public_targets = {a for a in audited if a.startswith("BoxCongruences.")}
    assert len(public_targets) == 4
    for n in nodes:
        if n["key"] in paper:
            n["paper"] = paper[n["key"]]
        n["ids"] = [index[a] for a in n["lean"]]
    marked = {a for n in nodes if n['status'] in ('model', 'ref', 'gap') for a in n['lean']}
    check_routes(dec, index, public_targets, anchors, marked)
    return len(audited - public_targets)


def check_routes(rows, idx, public, anchors, marked):
    """Test dependencies of the compiled statements, including proof bodies."""
    def closure(name):
        seen, todo = set(), [idx[name]]
        while todo:
            j = todo.pop()
            if j not in seen:
                seen.add(j)
                todo.extend(rows[j][4])
                todo.extend(rows[j][5])
        return {rows[j][0] for j in seen}

    old = {"ModularHyperbolas.ModelAlternative", "ModularHyperbolas.Geometry",
           "ModularHyperbolas.Support.RepetitionGeometry"}
    core = {"BoxMoments.Relative.PathInputs", "BoxMoments.Relative.Resolution",
            "OAI.NumberTheory.Vojta.TruncatedHeightInequality"}
    assert "offset_form" in anchors and old <= closure("offset_form")
    for target in ("offsets", "local_polynomials"):
        name = f"ModularHyperbolas.Companion.{target}_of_bounded_degree"
        support = closure(name)
        assert name in anchors and core <= support and old.isdisjoint(support), name
    for name in public:
        support = closure(name)
        assert (core | old | marked).isdisjoint(support), name
        assert not any(x.startswith(("BoxMoments.Geometry.FixedPair", "BoxMoments.Vojta.",
                                     "BoxMoments.Birational.SmoothBlowups", "OAI.NumberTheory."))
                       for x in support), name


def write(f, content, check):
    if check:
        if not f.is_file() or f.read_bytes() != content.encode():
            raise SystemExit(f"Outdated file {f.name}")
    else:
        f.write_bytes(content.encode())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Compare, do not rewrite")
    parser.add_argument("--index", type=Path, default=INDEX)
    args = parser.parse_args()
    data = json.loads(args.index.read_text(encoding="utf-8"))
    nodes = json.loads((GUIDE / "nodes.json").read_text(encoding="utf-8"))
    paper = claims()
    count = validate(data, nodes, paper)
    rows = data["decls"]
    edges = sum(len(set(r[4]+r[5])) for r in rows)
    stats = f"{len(paper)} numbered items · {count} statement checks · {len(rows):,} named declarations · {edges:,} references"
    data.update(nodes=nodes, statuses=LABELS, base=REPO + "/blob/" + PIN + "/",
                leanBase=REPO + "/blob/" + proof_ref() + "/", paths=PATHS, stats=stats)
    template = (GUIDE / "viewer.in").read_text(encoding="utf-8")
    assert template.count("@@DATA@@") == 1
    html = template.replace("@@DATA@@", encode(data).replace("<", r"\u003c"))
    write(GUIDE / "ProofGraph.html", html, args.check)
    body = markdown(data, stats, paper)
    write(GUIDE / "README.md", body, args.check)
    print(stats)
    print("Reader graph", len(nodes), "nodes,", sum(len(n["deps"]) for n in nodes),
          "links,", dict(Counter(n["status"] for n in nodes)))


def markdown(data, stats, paper):
    out = ["# Proof guide", "", stats, "",
           "[Paper](../paper/BoxCongruences.pdf) · [Detailed proof map](../PROOF_MAP.md) · "
           "[Download the offline graph](" + REPO + "/raw/refs/heads/" + PIN + "/" + HERE + "/guide/ProofGraph.html)", "",
           "Save the graph and open it in a browser. **Trace to inputs** displays a shortest path to each recorded input reachable from a selected Lean declaration. Exploration works offline. Only the links to GitHub and published sources need a connection.",
           "", "## Outline", "",
           "Arrows point from inputs to consequences. This outline groups related steps. The searchable graph separates the reader’s guide from references extracted by Lean.", "",
           "\x60\x60\x60mermaid", "flowchart TD",
           '  vo["Published truncated inequality"] --> sp["Rational specialization"]',
           '  bg["Resolution, heights and map spaces"] --> g["Data for each geometric model"]',
           '  g --> sp',
           '  c["Curve interpolation and path tests"] --> l["Numerical comparison"]',
           '  g --> l',
           '  d["BDPP and Lehmann–Xiao"] --> l',
           '  l --> m["Models for the diagonal argument"]',
           '  a["Affine families and integral contacts"] --> m',
           '  sp --> h["Conditional counting estimates"]',
           '  m --> h',
           '  h --> u["Short boxes and hyperbolas"]',
           '  h --> w["Partial leading coefficients"]',
           '  w --> y["Prime powers, forests and general conductors"]',
           '  u --> p["Rational and integral patches"]',
           '  sp --> p',
           '  g --> p',
           '  p --> b["Two-list bound"]',
           '  w --> b',
           '  r["Leading ratios"] --> b',
           '  b --> z["Three lists and specified sharp cases"]',
           '  w --> z',
           '  p --> z',
           '  x["Fifth-power obstruction"] -.-> o["Limit of the projection method"]',
           '  classDef input fill:#f3ebfc,stroke:#8562a4,color:#351d49',
           '  classDef model fill:#ffedc4,stroke:#a76409,color:#583306',
           '  classDef block fill:#d9f2ed,stroke:#1c8075,color:#0a403a',
           '  class vo,bg,d input', '  class g model', '  class r,c,a,x block',
           "\x60\x60\x60", "",
           "## How to read the evidence", "",
           "* **Lean proof** means the indicated mathematical step is checked with its stated local hypotheses. Follow the source link for its precise type.",
           "* **Conditional proof** means Lean proves the deduction from the indicated inputs. A successful kernel replay does not produce those inputs.",
           "* **Published input** links to the literature or to verification of an upstream result. The OpenAI theorem is a parameter in this build.",
           "* **Data to supply** lists the concrete geometric choices and identifications that the Lean proof still takes as data. These are distinct from a new conjecture.",
           "* **Unfinished step** identifies the older manuscript’s geometric alternative. The companion proof bypasses it.",
           "* **Open scope** marks a stronger conclusion which the paper does not claim.", "",
           "The reader’s arrows describe the mathematical argument, including applications of general lemmas. In the declaration view, a link is a reference in a Lean type, value, or both. The extractor contracts generated helper declarations until it reaches another named source item. This can give cycles for data types and definitions. It omits Mathlib internals, program-generated names without a source anchor, and the separate Challenge template. The graph cannot determine whether a mathematical hypothesis holds or a theorem statement matches the prose.", ""]
    lookup = {n["id"]: n for n in data["nodes"]}

    def jump(k):
        n = lookup[k]
        return f"[{n['key']} {n['name']}](#step-{k.lower()})"

    out += ["## Comparing the two translated-box proofs", "",
            "The earlier manuscript is marked **MH**. Its [original implication](#step-mhold) uses "
            "`ModelAlternative`. The [companion proof](#step-companion) obtains the counting conclusions "
            "without it. The graph builder traces references through types and bodies in both projects. "
            "It checks that the two companion statements from the bounded-degree theorem reach the upstream "
            "statement and the resolution and path records, and that they avoid the old geometric alternative. "
            "The four Comparator proofs reach none of those inputs. This is a check on the source dependencies. "
            "It does not infer a minimal list of mathematical assumptions.", "",
            "## Numbered results", "",
            "| Paper | Result | Evidence |", "| --- | --- | --- |"]
    for k, (f, lineno, _) in paper.items():
        n = next(n for n in data["nodes"] if n["key"] == k)
        out.append(f"| [{k}](../paper/sections/{f}.tex#L{lineno}) | {jump(n['id'])} | {LABELS[n['status']]} |")
    out += ["", "## What remains outside Lean", ""]
    for n in data["nodes"]:
        if n["status"] in ("model", "gap", "limit"):
            out.append("* **" + jump(n["id"]) + "** — " + n["detail"])
    out += ["", "## Proof sketches", ""]
    for n in data["nodes"]:
        out.extend([f'<a id="step-{n["id"].lower()}"></a>', "",
                    f'### {n["key"]} · {n["name"]}', "",
                    f'**{LABELS[n["status"]]}** · {n["detail"]}', ""])
        if n["deps"]:
            out.extend(["Uses " + " · ".join(jump(dep) for dep in n["deps"]), ""])
        refs = []
        for j in n["ids"]:
            row = data["decls"][j]
            path = source(data, row)
            dest = "../" + path[len(HERE)+1:] if path.startswith(HERE + "/") else "../../" + path
            name = row[0].removeprefix("BoxMoments.")
            refs.append(f"[\x60{name}\x60]({dest})")
        if n.get("url"):
            refs.append(f"[Source]({n['url']})")
        if refs:
            out.extend([" · ".join(refs), ""])
    out.extend(["## Regenerating the graph", "",
                "Keep both project directories side by side. Build both libraries and the Solution target with the pinned toolchain. From the box-congruences-and-moments directory, run", "",
                "\x60\x60\x60sh", "python3 guide/extract.py", "python3 guide/build.py --check", "\x60\x60\x60", "",
                "The Lean links in the downloaded graph follow the source revision in \x60paper/BoxCongruences.tex\x60. When a release changes the proofs, update both source URLs there and the printed short revision on the first page, then regenerate the graph.", "",
                "To update a proof sketch, edit \x60guide/nodes.json\x60. Run \x60python3 guide/build.py\x60 to regenerate the guide and interactive graph. The check rejects cycles in the reader’s guide, unknown anchors, unlisted numbered results, missing audit entries and stale outputs. The two Audit files share a name, so the standalone audit is compiled under a temporary module name from identical source bytes. The compiled proof index is rebuilt under \x60lean/.lake\x60.", ""])
    return "\n".join(out)


if __name__ == "__main__":
    main()
