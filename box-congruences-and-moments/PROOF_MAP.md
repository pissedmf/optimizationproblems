# Proof map

[Paper](paper/BoxCongruences.pdf) · [Lean entry point](lean/BoxMoments.lean) · [Checks](lean/Audit.lean)

The references below use the numbering in the consolidated paper. The namespace is `BoxMoments`. A theorem with a counting input is a proved implication. Its input appears as an ordinary parameter and must be supplied before the result can be applied. The paper uses (V) and standard geometric results to motivate and prove these inputs on paper.

## Reading the statements

* `sites a H` is the Cartesian product of integer intervals from `a i + 1` through `a i + H i`. Distinct integers that reduce to the same residue remain distinct.
* `Grid.top d c J x` extracts the indicated partial coefficient and evaluates the remaining variables. The empty extraction evaluates the polynomial. `atSite` also casts the integer inputs.
* `mixed s z w` averages over every frequency including zero. `weightMass` is the product of the sums of squared absolute values. Signs conjugate both weights and characters.
* `joint m J` is the real cast of the least common multiple. `scale H m` is the maximum over subsets, including the empty set. The error exponent and the implicit constant are independent arguments.
* `Audit.hyperbola_check`, `Audit.power_check`, `Audit.repeated_check`, `Audit.bilinear_check`, `Audit.adelic_check`, `Audit.field_check` and `Audit.values_check` expand the end results using explicit integer tuples, sums and extrema.

## Counting

| Paper | Main declarations | Inputs that remain |
| --- | --- | --- |
| 1.1 and §5 | [`Path.endpoint`](lean/BoxMoments/Counting/PathEndpoint.lean), [`Tiles.transfer`](lean/BoxMoments/Counting/Tiles.lean) | `Path.Strict` at the displayed degree cutoff with exponents ε/2 and ε/4. |
| 1.2 | [`Path.product_rigid`, `Path.product_good`](lean/BoxMoments/Polynomial/Paths.lean) | Unconditional local result over the algebraic closure, including inseparable substitutions. |
| 1.2 | [`products_of_paths`, `products_of_leading`, `modular_hyperbola`, `distinct_products`](lean/BoxMoments/Counting/Products.lean) | Either corresponding tiled estimate. The bound uses the stronger maximum version of the volume factor. |
| 1.3 and (5.8) | [`Leading.endpoint`, `Leading.tiled_endpoint`](lean/BoxMoments/Counting/Endpoint.lean), [`cut_strong`](lean/BoxMoments/Counting/Freeze.lean) | `Leading.StrictRanges d` on the nonempty restrictions of the degree vector. The empty restriction is proved separately. |
| (1.3), §7 | [`Grid.poly_coeff`, `Grid.degree_poly`, `Grid.eval_poly`](lean/BoxMoments/Polynomial/Grid.lean), [`Grid.top_specialize`](lean/BoxMoments/Polynomial/Specialize.lean), [`RationalData.order_top`](lean/BoxMoments/Polynomial/Clearing.lean) | Unconditional algebra, with the unit and degree hypotheses in the statements. |

### Integral zeros and systems in §6

| Paper | Main declarations | Inputs that remain |
| --- | --- | --- |
| §6.1, specialization | [`Specialization.certificate`, `Specialization.transfer`](lean/BoxMoments/Polynomial/Specialization.lean), [`Path.specialize_path`](lean/BoxMoments/Polynomial/Incidence.lean) | Unconditional. The Nullstellensatz over the algebraic closure of the rationals and clearing denominators give a finite set of exceptional primes. |
| §6.1, integral consequence | [`Path.good_box`, `integral`, `path_of_many`](lean/BoxMoments/Counting/Integral.lean), [`Path.rational_zeros`](lean/BoxMoments/Counting/RationalZeros.lean) | `Path.Short`. The prime is chosen after fixing the finite box and the system. |
| §6.1, mixed affine coordinates | [`Path.system_good`](lean/BoxMoments/Polynomial/Systems.lean), [`AffinePairs.count`](lean/BoxMoments/Counting/AffinePairs.lean) | `Path.Tiled` on the degree-two simplex. The increase in dimension is included in the exponent. |
| §6.1, extension fields | [`Blocks.detect`, `recover`, `rigid`](lean/BoxMoments/Polynomial/Embedding.lean), [`Blocks.count`](lean/BoxMoments/Counting/Extensions.lean) | `Path.Tiled` on the [block support](lean/BoxMoments/Polynomial/Blocks.lean). A trace-dual basis recovers the coordinates from all embeddings. |
| 6.1, rational functions | [`Fraction.prime_field`](lean/BoxMoments/Moments/PrimeField.lean) | `Path.Strict` for the rectangular support. Holds for every feasible real length vector. For a reduced presentation the denominator zeros are exactly the poles. |

For Theorem 6.1 the proof follows the second argument on page 19. First [subtract the value at infinity](lean/BoxMoments/Polynomial/Normalize.lean) and [discard zero weights](lean/BoxMoments/Analysis/Translations.lean). Split off [singleton zeros of the numerator](lean/BoxMoments/Moments/PrimeZeros.lean). On a signed piece, the [highest coefficient of a moving substitution](lean/BoxMoments/Polynomial/Moving.lean) excludes a nonconstant polynomial path. The [reduced count](lean/BoxMoments/Counting/Reduced.lean) permits a smaller degree in each coordinate. [Small primes](lean/BoxMoments/Moments/PrimePieces.lean) use the full box bound.

## Moments

| Paper | Main declarations | Inputs that remain |
| --- | --- | --- |
| (1.5), 8.4 | [`allocate`](lean/BoxMoments/Combinatorics/Allocation.lean), [`allocate_lcm`, `scale_divisors`](lean/BoxMoments/Combinatorics/Scale.lean) | Unconditional. Multiplicative slack gives a finite proof of the allocation. |
| (7.1) | [`energy_identity`](lean/BoxMoments/Analysis/Energy.lean), [`signed_identity`](lean/BoxMoments/Analysis/Mixed.lean), [`mixed_signed_pieces`](lean/BoxMoments/Analysis/Partition.lean) | Unconditional. The last estimate assumes the displayed bounds on signed fibres. |
| §7, reductions | [`mixed_reduction`, `mixed_sumset`](lean/BoxMoments/Analysis/Collisions.lean), [`one_list`, `reduce_mixed`](lean/BoxMoments/Arithmetic/Conductor.lean), [`reciprocal_lower`](lean/BoxMoments/Arithmetic/Necessity.lean), [`indicator_scale`](lean/BoxMoments/Moments/Rational.lean) | The obstruction uses the actual numbers of unit inputs. Choosing shifts of high unit density is separate. |
| 7.1 | [`Orientation.simultaneous`](lean/BoxMoments/Arithmetic/Approximation.lean), [`highest_band`](lean/BoxMoments/Arithmetic/Bands.lean), [`Orientation.prime_power`](lean/BoxMoments/Arithmetic/Orientation.lean) | Unconditional. The uniform finite label alphabet records all possible lower endpoints of a band. |
| 7.2 | [`rational_prime_power`, `reciprocal_prime_power`](lean/BoxMoments/Moments/PrimePower.lean) | `Leading.StrictRanges d` only. The constant is uniform in the prime, exponent, coefficients, shifts, supports and lengths. |
| 1.4(ii), §7 | [`Repeated.all_moduli`, `unnormalized`, `independent_equal_lengths`, `inverse_sumset`](lean/BoxMoments/Moments/Repeated.lean) | `Leading.StrictRanges` on the multiaffine box of the specified dimension. Uses the [factorial gcd bound](lean/BoxMoments/Arithmetic/Repeated.lean), [modulus selection](lean/BoxMoments/Arithmetic/Subpower.lean) and [finite Hölder inequality](lean/BoxMoments/Analysis/Powers.lean). |
| (7.3) | [`Bilinear.inverse_product`](lean/BoxMoments/Moments/Bilinear.lean), [`amplified`](lean/BoxMoments/Analysis/Amplification.lean) | Strict ranges for the two positive integer parameters. Jensen's inequality absorbs a phase into a weight. The zero-weight case is included. |
| 8.1 | [`Adelic.arbitrary_conductors`, `forest_bound`, `sharp_on_forest`, `sharp_one_deep`](lean/BoxMoments/Moments/Adelic.lean) | Multiaffine `Leading.StrictRanges` only. Includes arbitrary moduli, the minimum over forests and the case where at most one prime occurs to exponent three or higher. |
| 8.2 | [`triangular_mass`](lean/BoxMoments/Analysis/Triangular.lean), [`triangular_profile`, `stratified_energy`](lean/BoxMoments/Analysis/Profile.lean) | The norm bound assumes the stated labelled fibre counts. No independence after restricting to the event is used. |
| 8.3 | [`Records.retained_tie`, `retained_flat`, `threshold_small`](lean/BoxMoments/Arithmetic/Retained.lean) | Unconditional numerical inequalities, linked to the actual ordered records by [`read_steps`](lean/BoxMoments/Adelic/Record.lean). |

### How the arbitrary-conductor proof fits together

All modules below are in `BoxMoments.Adelic` unless otherwise indicated. The dependency order differs from the paper where a lemma is used more than once.

1. [Project](lean/BoxMoments/Adelic/Projection.lean) the coefficients to the exact prime powers. [Calculate](lean/BoxMoments/Adelic/Local.lean) the orders and read a residue label as a scaled phase. The tail equation proves that later inputs determine it.
2. [Form the polynomial](lean/BoxMoments/Adelic/Product.lean) over the integers on disjoint sets of variables. [Construct certificates](lean/BoxMoments/Adelic/Certificates.lean) on a common fibre. [Retain](lean/BoxMoments/Adelic/Retention.lean) the exponents of (8.1), with the improved threshold for equal positive levels.
3. [Classify the events](lean/BoxMoments/Adelic/Rules.lean) and [choose active primes](lean/BoxMoments/Adelic/Design.lean) for each subset using [the subpower estimate](lean/BoxMoments/Arithmetic/Strata.lean). For a single very large prime power the scan starts at half of the maximum level, rounded down. Only two cases are needed.
4. [Lift](lean/BoxMoments/Adelic/Lift.lean) and [combine](lean/BoxMoments/Adelic/Choice.lean) the tests. Consecutive scalar choices form a finite alphabet. On each line of choices at most one value fails a given test after a bounded loss. [Double counting](lean/BoxMoments/Adelic/Selection.lean) and [the global fibre estimate](lean/BoxMoments/Adelic/Global.lean) give the input to [`energy_bound`](lean/BoxMoments/Adelic/Energy.lean).
5. [Align the signs](lean/BoxMoments/Combinatorics/Forest.lean) using mathlib's `SimpleGraph.IsAcyclic`. [Restore lower levels](lean/BoxMoments/Adelic/Alignment.lean) after a common reversal at each prime. [Allocate the lengths](lean/BoxMoments/Adelic/Construction.lean) and apply the energy bound on every occupied piece. The [final theorem](lean/BoxMoments/Moments/Adelic.lean) minimizes over the finite set of admissible forests.

## Integral patches and rational values in §9

[`Patch.ChartSupply`](lean/BoxMoments/Patches/Chart.lean) is the explicit geometric input from Lemma 9.1. On every sufficiently large admissible instance it provides at least the half-exponent number of distinct rational parameters. The coordinate polynomials have bounded degree, a common denominator of polynomial size and one nonconstant leading numerator of polynomial size. No parameter height bound is used. The [problem data](lean/BoxMoments/Patches/Setup.lean) allow translated boxes, a smooth equation modulo each prime and boundedly many extra integral polynomial congruences at each prime divisor, with arbitrary exponents.

1. [`Chart.model`](lean/BoxMoments/Patches/Chart.lean) clears the parameters by the [rational root theorem](lean/BoxMoments/Patches/Roots.lean). The two new polynomials share a denominator of polynomial size.
2. [`interpolate_bound`](lean/BoxMoments/Patches/Interpolation.lean) controls the coefficients in a disc using a node minimizing the product of distances. [`separated_small`](lean/BoxMoments/Patches/Discs.lean) bounds the number of classes. [`Model.common`](lean/BoxMoments/Patches/Model.lean) keeps a common set for all the [substituted tests](lean/BoxMoments/Patches/Tests.lean).
3. The [gcd of node differences](lean/BoxMoments/Patches/Step.lean) works at every prime. [`integral_change`](lean/BoxMoments/Patches/Integral.lean) and [`centre_small`](lean/BoxMoments/Patches/Real.lean) give integral coefficients and their size bounds. [`Model.produce`](lean/BoxMoments/Patches/Assemble.lean) preserves injectivity and the parameter zero. [`integral_of_model`](lean/BoxMoments/Patches/Supply.lean) accounts for the full loss in the number of nodes. Together these prove [`integral_patches`](lean/BoxMoments/Patches/Chart.lean), the form of Lemma 9.2 for the integral tests above. The paper also allows arbitrary local coefficients.
4. For Lemma 9.3, [`power_smooth`](lean/BoxMoments/Patches/PowerCurve.lean) checks the input equation. [McCoy’s theorem and the Wronskian](lean/BoxMoments/Patches/Differential.lean) handle cancellation in the residue ring and constancy in characteristic zero. For coefficient bounds U and V the explicit lifting condition is `(b+c)(2D+1)DUV < N` in [`bracket_vanishes`](lean/BoxMoments/Patches/Small.lean). The [single-patch identity](lean/BoxMoments/Patches/Ratio.lean) and [representative selection](lean/BoxMoments/Patches/Distinct.lean) give [`rational_values`](lean/BoxMoments/Patches/Values.lean). [`values_of_charts`](lean/BoxMoments/Patches/Chart.lean) puts the chain together.

## Remaining proof boundary

The geometric derivation of the strict estimates in §§2–5, the four-variable surface comparison, the geometric construction of the rational parametrizations in Lemma 9.1 and the sharper two-list, three-list and obstruction results in §§10–13 are outside the verified chains listed above. In particular, the library does not claim a formal proof of (V), a proof of the full paper from (V) alone, or an unconditional solution of the general mixed problem.

The [verification script](lean/scripts/verify.py) compares the set of library files with both the axiom audit and the kernel replay. The audit examines every imported project declaration, rejects project axioms and accepts dependencies only on `propext`, `Classical.choice` and `Quot.sound`. The number of declarations in Lean includes generated lemmas. The script reports the source count separately.
