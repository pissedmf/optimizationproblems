# Box congruences and reciprocal moments

[Read the paper](paper/BoxCongruences.pdf) · [Browse the Lean proofs](lean/BoxMoments) · [Check the proof map](PROOF_MAP.md)

How many points in a translated integer box can give the same product, or the same sum of reciprocals, modulo an integer? In the reciprocal problem each subset of the lists can force an obstruction. This collection develops the two counting tests, derives their applications to moments and studies the interaction of these obstructions at different primes.

The [57-page writeup](paper/BoxCongruences.pdf) integrates six manuscripts. It uses one notation throughout, gives a dependency diagram on page 2 and locates the original theorem numbers in the closing concordance. The counting estimates derived from geometry assume the fixed-pair truncated height inequality **(V)** on page 3. The general mixed problem retains a possible loss.

## What Lean verifies

The project builds on **(V)** and the cited geometric results. These are explicit inputs. The main counting and moment estimates also require the indicated resolution and curve data. The expanded statements in the audit start from those inputs and construct the arithmetic models. Section 2.5 gives the finite version of the clustered interpolation proof used in Lean. The [proof map](PROOF_MAP.md#remaining-proof-boundary) distinguishes those inputs from the deductions checked in Lean. [Audit.lean](lean/Audit.lean) checks the principal statements with their hypotheses visible.

The finite path criterion, the large-modulus passage to exact equations, the leading-ratio bound in every positive bidegree and the fifth-power obstruction are unconditional. In the interpolation arguments Lean proves the local dimension bounds for separate factors, general polynomials and exact equations. For [clustered contacts](lean/BoxMoments/Clustered/Conclusion.lean) Lean constructs the normalization and Taylor expansions from a basis of bounded sections, the product formula and local parameters at the marks. The [simultaneous proof](lean/BoxMoments/Normalization/Simultaneous.lean) counts the fixed equations once.

For §§3–5 Lean [constructs the three arithmetic models](lean/BoxMoments/Relative/Realization.lean) from the affine family, resolution data and reduced curves. This includes the [three numerical comparisons](lean/BoxMoments/Pullbacks/Comparison.lean), divisor lists, inverse formulas, simultaneous lifts and local height calculations. The [proof map](PROOF_MAP.md#realizing-the-three-comparison-lists) gives the individual steps and the remaining geometric inputs.

For §6.2 Lean [computes the divisor presentation](lean/BoxMoments/Surface/Quotient.lean) of the four-variable example. The [numerical class formula and threshold of 3/4](lean/BoxMoments/Surface/Global.lean) use the standard pushforward and intersection identities for the blowups, generation by prime classes and numerical triviality of principal divisors. This calculation is independent of (V).

For §9.1 the [incidence model](lean/BoxMoments/Incidence/Realization.lean) is constructed in Lean from [general resolution and metric data](PROOF_MAP.md#the-smooth-incidence-inequality). This step is independent of (V). The height estimate then uses (V) on the resulting fixed pair.

The [original modular-hyperbolas library](../modular-hyperbolas-lean) also has a [companion proof](../modular-hyperbolas-lean/Companion.lean) that applies these constructions to its counting statements and the four-variable example. Both libraries build independently.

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

## Reproduce the results

Start in this directory. The Lean project has its own toolchain and Lake manifest. It can be used independently of the other folders in this repository.

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
```

The verifier builds the library, checks independently expanded theorem statements, audits axiom dependencies and runs `leanchecker` over the project modules. It needs Lean via elan and Python 3.10 or later. The [audit file](lean/Audit.lean) can also be read by itself. The [project metadata](formalization.yaml) lists the main declarations and their scope. Kernel replay uses one worker by default to limit memory use. Set `BOX_REPLAY_THREADS` to change it.

For the numerical tables, the off-diagonal examples and the fifth-power period enumeration, run the following from this directory.

```sh
python3 checks/examples.py --full
```

These are exact finite computations using the Python standard library. The proof of an asymptotic bound does not depend on them.

## Edit the paper

The [main TeX file](paper/BoxCongruences.tex) imports the section files. The diagram is included as a vector PDF. To rebuild, run the following commands from this directory.

```sh
cd paper
tectonic BoxCongruences.tex
```

The optional [figure script](paper/route.py) uses ReportLab. Running it is necessary only to edit the diagram.

## Provenance

The paper is a synthesis of the six drafts identified in its concordance. The exposition, formalization and checks were prepared with AI assistance. The [pinned mathlib revision](lean/lakefile.toml) provides the underlying algebra, analysis, finite combinatorics and number theory.

* The normalization and clustered interpolation arguments occur in *Polynomial Congruences*, Lemmas 2.1 and 2.2. Sections 2.4–2.5 of the synthesis give the version with finite local expansions used here.
* The concrete choices of families, ideals and divisors follow §6 of *Interpolating Surfaces*, *Polynomial Congruences* and *Reciprocal Moments* and §§7–8 of *Joint Collisions*. The [proof map](PROOF_MAP.md#remaining-proof-boundary) records the geometric hypotheses behind those constructions.
* The bibliography credits the general results used in the drafts, including resolution, cone duality, deformation theory and the theory of heights. These source references describe the origin of each argument in the collection. They make no claim of priority.
