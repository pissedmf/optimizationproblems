# Box congruences and reciprocal moments

[Read the 60-page paper](paper/BoxCongruences.pdf) · [Follow the proofs](guide) · [Download the interactive graph](https://github.com/pissedmf/optimizationproblems/raw/refs/heads/modular-hyperbolas-lean/box-congruences-and-moments/guide/ProofGraph.html) · [Inspect four independent statements](lean/Challenge.lean)

How many points of a translated integer box can have the same product modulo $q$? What changes if one counts sums of reciprocals instead? In a box of volume $M$ the product problem has scale $1+M/q$. For reciprocal sums every subset of the lists can produce a different obstruction. The paper develops a common geometric argument and tracks these obstructions prime by prime.

**The geometric upper bounds are conditional.** Lean proves the deductions with the hypotheses shown in the [expanded statements](lean/Audit.lean). The four results [compared separately](lean) use Mathlib alone. The sharp bound for all mixed conductors remains open in this work.

## Choose a route

| Goal | Where to look |
| --- | --- |
| Understand the proof in a few minutes | Page 2 of the [paper](paper/BoxCongruences.pdf) and the [proof sketches](guide#proof-sketches) |
| Check one result | [All 37 numbered items](guide#numbered-results) with source links and hypotheses |
| See what is still needed | [Geometric inputs and the unfinished alternative proof](guide#what-remains-outside-lean) |
| Review the four comparison targets | [Plain-language statements](lean), [Challenge](lean/Challenge.lean), [Solution](lean/Solution.lean) and [local verification record](lean/VERIFICATION.txt) |
| Trace details across modules | [Proof map](PROOF_MAP.md) and [instructions to regenerate the graph](guide#regenerating-the-graph) |
| Compare the earlier translated-box manuscript | [Two counting arguments](../modular-hyperbolas-lean/PROOF_MAP.md) and [their dependencies](guide#comparing-the-two-translated-box-proofs) |

Save the interactive graph and open it in a browser. The paper view shows a proof sketch at each step. The Lean view follows actual references in declarations and proof terms. **Trace to inputs** displays the shortest chains to named inputs. Browsing works offline. Source links open on GitHub.

## What Lean verifies

The library proves the [degree-one specialization](lean/BoxMoments/Vojta/Specialization.lean) from the [OpenAI bounded-degree theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean) supplied as a hypothesis. It proves [finiteness of boundary reductions](lean/BoxMoments/Vojta/Finite.lean), exact normalization of the prime count and the effect of omitting finitely many primes. The [upstream verification report](https://math.mit.edu/~drew/vojta/) concerns the separate OpenAI development.

For [clustered interpolation](lean/BoxMoments/Clustered/Conclusion.lean) Lean constructs the normalization and Taylor expansions from the curve, pole-space and local parameter data. The [simultaneous proof](lean/BoxMoments/Normalization/Simultaneous.lean) counts the fixed equations once. The [arithmetic models](lean/BoxMoments/Relative/Realization.lean) and [incidence model](lean/BoxMoments/Incidence/Realization.lean) are constructed from the specified geometric inputs. Lean proves the resulting comparisons, point counts and moment bounds with those inputs.

The [assumption guide](INPUTS.md) separates known general research results from the task of exhibiting compatible data on each concrete scheme. That last task is not fully mechanized. A proof with no extra axioms may still have substantial mathematical hypotheses.

## Find a manuscript

| Source | In the paper | Lean entry points |
| --- | --- | --- |
| Interpolating Surfaces | §§1–2, 6 | [Separate factors](lean/BoxMoments/Factors/Conclusion.lean) · [Product estimate](lean/BoxMoments/Counting/Products.lean) · [Four-variable example](lean/BoxMoments/Surface) |
| Polynomial Congruences | §§1–6 | [Path criterion](lean/BoxMoments/Witness) · [Identity interpolation](lean/BoxMoments/Jets/Conclusion.lean) · [Counting](lean/BoxMoments/PathGeometry/Applications.lean) |
| Reciprocal Moments | §§1–3, 7–8 | [Successive poles](lean/BoxMoments/Poles/Conclusion.lean) · [Prime powers](lean/BoxMoments/Moments/PrimePower.lean) · [Bilinear estimate](lean/BoxMoments/Moments/Bilinear.lean) |
| Adelic Moments | §§7–10 | [Local tests](lean/BoxMoments/Adelic) · [Arbitrary conductor](lean/BoxMoments/Moments/Adelic.lean) |
| Joint Collisions | §§9–10 | [Incidence model and bound](lean/BoxMoments/Incidence/Realization.lean) · [Leading ratios](lean/BoxMoments/Divisors/Padic.lean) · [Two lists](lean/BoxMoments/Incidence/Applications.lean) |
| Three Lists | §§11–13 | [Three lists](lean/BoxMoments/Incidence/Applications.lean) · [Triangles](lean/BoxMoments/TriangleMoment/Sharp.lean) · [Obstruction](lean/BoxMoments/Obstruction/Conclusion.lean) |

<details>
<summary>Full guide to the proof modules</summary>

| Start here | What it gives |
| --- | --- |
| [Fixed pairs](lean/BoxMoments/Vojta) | Degree-one specialization, exact normalization and finiteness. |
| [Unit density](lean/BoxMoments/Sharpness) | One choice of shifts witnessing all subset scales. |
| [Finite curve comparison](lean/BoxMoments/Positivity) | The alternative volume proof in §3. |
| [Nonzero-target averages](lean/BoxMoments/Counting/Averages.lean) | The two mean-value computations in §6.1. |
| [Path counts](lean/BoxMoments/PathGeometry/Applications.lean) | Theorems 1.1, 1.2 and 6.1 with the [path model assumptions](lean/BoxMoments/PathGeometry/Model.lean). |
| [Systems](lean/BoxMoments/Systems) | A common square system and the exact equations at large moduli. |
| [Finite path tests](lean/BoxMoments/Witness) | Closedness over the integers, chart identities and a uniform order estimate. |
| [Affine graph and diagonal](lean/BoxMoments/Relative/Resolution.lean) | The [open preserved by resolution](PROOF_MAP.md#the-graph-and-the-open-preserved-by-resolution), the ideal of the small diagonal and the generators of the powered witness ideal. |
| [Maps of curves](lean/BoxMoments/MapSpaces) | Equations fixing shared maps, pole divisors and contacts, bases of the enlarged pole spaces and recovery in [all three cases](PROOF_MAP.md#constructing-the-constrained-locus-in-3). |
| [Separate factors](lean/BoxMoments/Factors/Conclusion.lean) | Both parts of Lemma 2.1, including [exact identities](lean/BoxMoments/Factors/Exact.lean) over arbitrary field extensions. |
| [Successive poles](lean/BoxMoments/Poles/Conclusion.lean) | Lemma 2.2 with Krull local dimension, using the product formula on the source curve and the pole bounds. |
| [Taylor coefficients](lean/BoxMoments/Jets/Conclusion.lean) | Lemma 2.5 with a joint table of Taylor coefficients, followed by the [exact comparison](lean/BoxMoments/Deformations/ExactComparison.lean). |
| [Clustered interpolation](lean/BoxMoments/Clustered) | Lemma 2.4 from [finite approximations](lean/BoxMoments/Parameters), [a normalized deformation](lean/BoxMoments/Normalization) and [an actual jet](lean/BoxMoments/Expansion), followed by the [comparison](lean/BoxMoments/Deformations/ClusterComparison.lean). |
| [Geometric reduction](lean/BoxMoments/Geometry/Applications.lean) | Theorems 1.3 and 8.1 with the [model assumptions](lean/BoxMoments/Geometry/Model.lean) and [fixed-pair inequality](lean/BoxMoments/Geometry/Fixed.lean) visible. |
| [Divisors on curves](lean/BoxMoments/Pullbacks) | [Compute the degrees](PROOF_MAP.md#from-individual-divisors-to-the-three-numerical-lists) of the three lists from individual Cartier pullbacks and the local generators of the principalized ideals. |
| [Relative family](lean/BoxMoments/Families) | Shared equations, geometric integrality, specialization, rational points in the required opens and the certificate for exact equations. |
| [Counting from geometry](lean/BoxMoments/Relative/Counting.lean) | Both counting theorems with the remaining geometric hypotheses [listed here](PROOF_MAP.md#deriving-the-estimates-on-lifted-tuples-in-5). |
| [Heights and curves](lean/BoxMoments/Sections/Height.lean) | Common open from cone duality, density and the gluing and metric data for rational big classes. |
| [Local discrepancy](lean/BoxMoments/Discrepancy/Log.lean) | The determinant of the pulled-back logarithmic forms and the ordinary blowup contribution in Lemma 4.3. |
| [Changing the modulus](lean/BoxMoments/Modulus) | Integral elimination and preservation of all required order inequalities. |
| [Selecting sites](lean/BoxMoments/Support) | Prime ideals of relations, large residue classes, distinct tuples and integral coefficient lifts. |
| [Counting endpoints](lean/BoxMoments/Counting) | The strict hypotheses and their consequences for shifted integer boxes. |
| [Polynomial methods](lean/BoxMoments/Polynomial) | Specialization to large primes, path rigidity, partial coefficients and finite extensions. |
| [Four-variable comparison](lean/BoxMoments/Surface) | The sharp interpolation rate for curves, the dimension-two example and the threshold in boundary coordinates. |
| [Moment estimates](lean/BoxMoments/Moments) | The main conditional theorems, including the minimum over forests. |
| [Local tests and averaging](lean/BoxMoments/Adelic) | The proof of the arbitrary-conductor estimate, from prime-power projections through the global count. |
| [Birational geometry](lean/BoxMoments/Birational) | Generic opens, projective heights over ℚ, and divisor comparisons from smooth-centre resolution and metric data. |
| [Incidence charts](lean/BoxMoments/Incidence) | Smoothness, the blowup Jacobian, the height estimate and its consequences for list estimates. |
| [Local heights](lean/BoxMoments/Metrics) | Control of all primes in the exceptional height and a bound for projective images. |
| [Smooth equations](lean/BoxMoments/Smooth) | Deriving a bounded-degree equation from the incidence height inequality and stating the resulting moment theorems. |
| [Polynomial parametrization](lean/BoxMoments/Curves) | Lüroth’s theorem, a rational inverse and descent of the parameter to the ground field. |
| [Uniform bounds](lean/BoxMoments/Asymptotic) | Passing between growing finite boxes and a field of sequences with controlled height. |
| [Integral patches](lean/BoxMoments/Patches) | Interpolation at the real and finite places, integral coefficients and rational values. |
| [Local coefficients](lean/BoxMoments/AdicTests) | Lemma 9.2 with arbitrary p-adic coefficients and positive real radii. |
| [Two lists](lean/BoxMoments/Pairing) | Reduction to the joint conductor, the two readings of a collision, grouping by leading coefficients and iteration. |
| [Two-prime collisions](lean/BoxMoments/Secants) | The exact two-sixth-power collision bound and an alternative proof for exponents three and four. |
| [Separate coordinate costs](lean/BoxMoments/Separate) | The alternative two-list bound from degree-two incidence models, including the first lost digit at exponent six. |
| [Local congruences](lean/BoxMoments/Local) | Turning leading ratios into compatible labels and recovering the input digits at every prime. |
| [Leading ratios](lean/BoxMoments/Divisors) | A proof of Lemma 10.3 via discrete valuation rings, truncated derivations, monic equations and approximation in the p-adic integers. |
| [Integral identity](lean/BoxMoments/Rees) | The monic equation over the universal integer coefficient ring, in all positive degrees. |
| [Root separation](lean/BoxMoments/Ratio) | Uniform counting of approximate roots and the alternative integral identity when one factor is linear. |
| [Three lists](lean/BoxMoments/Triples) | The four signed readings, recovery from a weak pair test and the bound on the full-volume loss. |
| [Conductor triangles](lean/BoxMoments/TriangleMoment/Sharp.lean) | The five-term density for cubes and fourth powers, and the two-deep cancellation event at fifth powers. |
| [Six copies](lean/BoxMoments/Cycles/Combine.lean) | The two triangle sums and recombination of matched classes. |
| [Sign conflicts](lean/BoxMoments/Conflicts/Selection.lean) | Selecting the cancelling edge and proving the order and label tests. |
| [Fixed classes](lean/BoxMoments/Reductions/Profiles.lean) | Three weighted estimates at actual reciprocal frequencies, including the three-cube case. |
| [Reduced triangle estimates](lean/BoxMoments/Triangles) | Bounds for the reduced fourth- and fifth-power systems, cubic degree patterns and the extra-digit argument. |
| [Triangle projections](lean/BoxMoments/Periods/Wide.lean) | Lemma 12.2 on projection and integral recovery, including the case of overlapping prime factors. |
| [Unit frequencies](lean/BoxMoments/Widths) | Averaging over local dilations, controlling the failing subsets and combining the two repeated-list estimates. |
| [Fifth-power obstruction](lean/BoxMoments/Obstruction) | Actual reciprocal collisions and lower bounds for period lengths and pair areas in Proposition 13.2. |
| [Quotient plane](lean/BoxMoments/Projection) | Lemma 13.3 and the fourth reading. The projection and area estimates are unconditional. The curve extraction uses (V) and the plane and incidence models. |
| [Prescribed directions](lean/BoxMoments/Lines/Conclusion.lean) | Corollary 13.4, with a linear piece on a large fibre or bounded parameters for a projected curve. |
| [Four prime cubes](lean/BoxMoments/FourCubes/Conclusion.lean) | An unconditional limit to the four-reading counting argument at the volume boundary. |
| [Statement checks](lean/Audit.lean) | Expanded versions of the estimates that make all normalizations visible. |

</details>

## Reproduce

From this directory, with Git, elan and Python 3.10 or newer, run

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
```

Lean 4.37.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned. The script checks the adapted statement source, builds the library and solution, checks 71 expanded statements, audits private and public declarations, and replays the proof modules. To run Comparator in a separate checkout see the [comparison instructions](lean#reproduce). See the [companion instructions](../modular-hyperbolas-lean#reproduce) for the earlier manuscript.

To reproduce the numerical examples and compile the paper, start in the directory containing this README.

```sh
python3 checks/examples.py --full
cd paper
pdflatex -no-shell-escape -halt-on-error BoxCongruences.tex
pdflatex -no-shell-escape -halt-on-error BoxCongruences.tex
pdflatex -no-shell-escape -halt-on-error BoxCongruences.tex
```

The example calculations use exact integers. The included [vector figure](paper/route.pdf) needs no additional setup. To edit it, use [route.py](paper/route.py) with ReportLab.

## Provenance

Aditya ([@pissedmf](https://github.com/pissedmf)) supplied the six drafts and directed the project. OpenAI Codex prepared the integrated exposition, Lean proofs, audit scripts and reader guide. The supplied drafts do not name authors. No priority or independent human review is claimed. See the [source concordance](paper/sections/notes.tex), [project metadata](formalization.yaml) and [comparison metadata](lean/formalization.yaml).

The normalization and clustered interpolation come from *Polynomial congruences in short boxes*, Lemmas 2.1 and 2.2. The geometric choices follow §6 of the first three drafts and §§7–8 of *Joint reciprocal collisions*. The [reference list](paper/sections/notes.tex) and [guide to inputs](INPUTS.md) identify external mathematics. The adapted statement file is credited in [Upstream.lean](lean/BoxMoments/Vojta/Upstream.lean) under the [Apache-2.0 license](../LICENSE).
