# Box congruences and reciprocal moments

[Read the paper](paper/BoxCongruences.pdf) · [Browse the Lean proofs](lean/BoxMoments) · [Check the proof map](PROOF_MAP.md)

How many points in a translated integer box can give the same product, or the same sum of reciprocals, modulo an integer? In the reciprocal problem each subset of the lists can force an obstruction. This collection develops the two counting tests, derives their applications to moments and studies the interaction of these obstructions at different primes.

The [55-page writeup](paper/BoxCongruences.pdf) integrates six manuscripts. It uses one notation throughout, gives a dependency diagram on page 2 and locates the original theorem numbers in the closing concordance. The counting estimates derived from geometry assume the fixed-pair truncated height inequality **(V)** on page 3. The general mixed problem retains a possible loss.

**Formalization status.** The Lean 4 library derives both counting theorems, the product estimate and the prime-field and arbitrary-conductor moment bounds from (V) and explicit geometric assumptions. These include fixed projective models, local metric and section data and the geometric data for moving curves. Lean derives the height bounds used on the lifted tuples. The change of modulus, selection of sites and lifts, and the numerical arguments use no further conjecture.

The finite path test, its uniform order estimate and the passage from a large composite modulus to exact equations are unconditional. For interpolation the geometric input supplies moving families, their pole data and local expansions. Lean then proves the dimension bounds, makes the simultaneous comparison and derives the strict counts and their endpoints. The prime-power and repeated moment bounds and the bilinear estimate use the partial-coefficient count.

For the parametrization in §9 the library proves smoothness on the incidence charts and the height inequality on page 28 from (V) and resolution data. Combined with the path estimate this gives rational parameters of bounded height, integral patches for simultaneous tests with arbitrary p-adic coefficients, and a bound for the number of distinct rational quotients. The p-adic leading-ratio lemma and the universal integral identity in §§10.8–10.9 are unconditional in all positive bidegrees.

The [two- and three-list theorems](lean/BoxMoments/Incidence/Applications.lean) now start with (V) and the specified models. The dimension-two comparison gives the sharp two-list estimate and the four-input corollary. Dimension three gives Theorem 11.1, including both criteria that remove the loss. Dimension four gives both special-width estimates in Theorem 11.2. For conductor triangles the library proves [Theorem 12.1 and Proposition 13.1](lean/BoxMoments/TriangleMoment/Sharp.lean). Only the former gives a full moment estimate for unrestricted lengths. [Proposition 13.2](lean/BoxMoments/Obstruction/Conclusion.lean) constructs an unconditional family where three possible projections fail. It gives no counterexample to the moment estimate. The [fourth reading](lean/BoxMoments/Projection/Conclusion.lean) gives a line or a projected curve in each large class with no fixed coordinate. Lifting that curve remains open. The finite harmonic analysis, arithmetic interpolation, record polynomials and graph arguments are unconditional. [The proof map](PROOF_MAP.md) lists the precise boundary. The full geometric deduction from (V) remains open in Lean.

## Reading the proofs

| Start here | What it gives |
| --- | --- |
| [Path counts](lean/BoxMoments/PathGeometry/Applications.lean) | Theorems 1.1, 1.2 and 6.1 with the [path model assumptions](lean/BoxMoments/PathGeometry/Model.lean). |
| [Systems](lean/BoxMoments/Systems) | A common square system and the exact equations at large moduli. |
| [Finite path tests](lean/BoxMoments/Witness) | Closedness over the integers, chart identities and a uniform order estimate. |
| [Maps of curves](lean/BoxMoments/Deformations/Reduction.lean) | Partial-coefficient comparison in Theorem 3.1 from reductions, local equations, evaluation and tangent data, and the stated cone hypotheses. |
| [Successive poles](lean/BoxMoments/Poles/Conclusion.lean) | Lemma 2.2 with Krull local dimension, using the product formula on the source curve and the pole bounds. |
| [Clustered interpolation](lean/BoxMoments/Cluster) | The normalization, multiplicity count and formal series argument in Lemmas 2.4 and 2.5. |
| [Geometric reduction](lean/BoxMoments/Geometry/Applications.lean) | Theorems 1.3 and 8.1 with the [model assumptions](lean/BoxMoments/Geometry/Model.lean) and [fixed-pair inequality](lean/BoxMoments/Geometry/Fixed.lean) visible. |
| [Counting from local data](lean/BoxMoments/LocalHeights/Counting.lean) | Both counting theorems using local frames and a rational inverse map, with the remaining geometric hypotheses [listed here](PROOF_MAP.md). |
| [Heights and curves](lean/BoxMoments/Sections/Height.lean) | Common open from cone duality, density and the gluing and metric data for rational big classes. |
| [Local discrepancy](lean/BoxMoments/Discrepancy/Log.lean) | The determinant of the pulled-back logarithmic forms and the ordinary blowup contribution in Lemma 4.3. |
| [Changing the modulus](lean/BoxMoments/Modulus) | Integral elimination and preservation of all required order inequalities. |
| [Selecting sites](lean/BoxMoments/Support) | Prime ideals of relations, large residue classes, distinct tuples and integral coefficient lifts. |
| [Counting endpoints](lean/BoxMoments/Counting) | The strict hypotheses and their consequences for shifted integer boxes. |
| [Polynomial methods](lean/BoxMoments/Polynomial) | Specialization to large primes, path rigidity, partial coefficients and finite extensions. |
| [Four-variable comparison](lean/BoxMoments/Surface) | The sharp interpolation rate for curves, the dimension-two example and the threshold in boundary coordinates. |
| [Moment estimates](lean/BoxMoments/Moments) | The main conditional theorems, including the minimum over forests. |
| [Local tests and averaging](lean/BoxMoments/Adelic) | The proof of the arbitrary-conductor estimate, from prime-power projections through the global count. |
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

## Reproduce the results

Start in this directory. The Lean project has its own toolchain and Lake manifest. It can be used independently of the other folders in this repository.

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
```

The verifier builds the library, checks independently expanded theorem statements, audits axiom dependencies and runs `leanchecker` over the project modules. It needs Lean via elan and Python 3.10 or later. The [audit file](lean/Audit.lean) can also be read by itself. Kernel replay uses one worker by default to limit memory use. Set `BOX_REPLAY_THREADS` to change it.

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

The paper is a synthesis of the six drafts identified in its concordance. The exposition, formalization and checks were prepared with AI assistance. The [pinned mathlib revision](lean/lakefile.toml) provides the underlying algebra, analysis, finite combinatorics and number theory. The bibliography records the geometric inputs. The formalization is a separate project with its own verification instructions.
