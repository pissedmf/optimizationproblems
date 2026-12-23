# From the manuscript to Lean

All declarations in the stand-alone library are in `ModularHyperbolas`, apart from the independent statement `offset_form` in [Audit.lean](Audit.lean). The optional [Companion.lean](Companion.lean) imports both libraries. Its declarations are in `ModularHyperbolas.Companion`.

## The companion proof

This route uses the [clustered interpolation and exact comparisons](../box-congruences-and-moments/PROOF_MAP.md#from-the-height-inequality-to-theorems-11-12-and-61). The main statements retain the original definitions of the translated box, weighted volume, unit fibre and local conditions.

1. In [`Companion.value` and `good`](Companion.lean), lift coefficients to the integers and read them over each full prime-power ring and over the algebraic closure of its residue field. The coordinate degree bound is required only after the first reduction. The prohibition on polynomial curves implies the bounded-degree path test at every cutoff. The derivative hypothesis in `LocalConditions` can be left unused.
2. [`Companion.strict`](Companion.lean) applies [`BoxMoments.Relative.endpoint`](../box-congruences-and-moments/lean/BoxMoments/Relative/Counting.lean). Its inputs are (V) for the permitted fixed pairs and the [resolution and reduced-curve data](../box-congruences-and-moments/PROOF_MAP.md#deriving-the-estimates-on-lifted-tuples-in-5) at each small exponent. Taking the smaller of the desired exponent and one proves the original `StrictBound`. The [partition theorem](ModularHyperbolas/Endpoint.lean) then proves `WeightedBound` and `UnitBound`. This route uses neither `Geometry` nor `ModelAlternative` from [Main.lean](ModularHyperbolas/Main.lean).
3. [`Companion.local_polynomials`](Companion.lean) gives Theorem 1.3 using `ResidueConditions`. [`Companion.offsets`](Companion.lean) gives the exact count of Theorem 1.1 with one constant for both dimensions. The original [cube](ModularHyperbolas/Cube.lean) and [prime](ModularHyperbolas/Prime.lean) corollaries apply to `Companion.products`.
4. For Proposition 13.1, [`Companion.threefold`](Companion.lean) constructs `Threefold.DivisorData` from the two blowup stages and the class assumptions of [the numerical calculation](../box-congruences-and-moments/lean/BoxMoments/Surface/Numerical.lean). Pushing down through both stages gives the test functional. The effective cone agrees with the closure of the cone of all prime classes. [`Companion.gap`](Companion.lean) proves the difference is one quarter. This argument does not use (V).

The versions `Companion.offsets_of_bounded_degree` and `Companion.local_polynomials_of_bounded_degree` use [the rational specialization](../box-congruences-and-moments/lean/BoxMoments/Vojta/Specialization.lean). For each concrete scheme the [geometric data](../box-congruences-and-moments/INPUTS.md) include a compatible presentation. The [reader’s graph](../box-congruences-and-moments/guide) distinguishes this route from the original geometric alternative and checks their dependencies separately.

## The original proof and its inputs

The remaining tables concern the stand-alone reduction in [Main.lean](ModularHyperbolas/Main.lean). Its original geometric premises are still visible in the theorem statements.

1. **Which pairs qualify for (V)?** [FixedPair.lean](ModularHyperbolas/FixedPair.lean) uses actual smooth proper geometrically integral schemes over $\mathbb Q$ and rational sections outside a closed boundary. `FixedPair.truncated_iff` proves that an inequality on these points outside a proper closed set is equivalent to the filter formulation. `FixedPair.of_degree_one` simplifies the degree and discriminant terms. The predicate selecting the pairs still has to enforce projectivity, the reduced simple normal crossings condition, the choice of an ample divisor, genuine Weil heights and the boundary-reduction interpretation of the prime sets. This older formulation has no direct import of the OpenAI proof. The companion route uses a separately checked specialization of its statement.
2. **How do the models arise?** [`Geometry`](ModularHyperbolas/Main.lean) asks for the Section 3 blowup data, bounded-degree proper intersections and `ModelAlternative`. The last input must turn a growing centered sequence on minimal supports into either diagonal models or incidence models. It contains much of the hard geometry. Once the numerical height inequality holds, both alternatives are impossible in the strict range. Thus proving this input bears the central burden of excluding large supported sequences. The conditional counting theorems cannot serve as an independent verification of this step.
3. **What does the library deduce?** The verified implications sum the prime-power contributions, extract an equation, minimize dimension, reach the two contradictions from model data, recover a uniform constant and restore the endpoint. The final specialization to products verifies the gradient and the polynomial-curve condition in the algebraic closure. The exponent and implied constant are uniform in all local equations, site sets and moduli for fixed degrees.

## Counting and arithmetic

| Source | Declaration and file | What the proof checks |
| --- | --- | --- |
| §1, integer sites | [`offset_count`](ModularHyperbolas/LongSide.lean), [`card_sites`](ModularHyperbolas/Counting.lean) | The translation is a bijection and there are exactly $M$ integer sites. |
| Theorem 1.1 | [`uniform_unit_products`](ModularHyperbolas/Main.lean) | One constant for dimensions 2 and 3, assuming the height and model inputs. |
| Corollary 1.2 | [`balanced_cube`, `prime_power_box`](ModularHyperbolas/Cube.lean) | Both follow from `UnitBound 3`, including the floor and the exponent change. |
| Theorem 1.3 | [`local_polynomial_bound`](ModularHyperbolas/Main.lean), [`lift_local`](ModularHyperbolas/Local.lean) | Short-box reduction with the same model inputs. The local equations may be specified directly in residue rings. |
| Theorem 1.3 ⇒ 1.1 | [`unit_local`](ModularHyperbolas/Local.lean), [`unit_of_weighted`](ModularHyperbolas/Endpoint.lean) | A nonzero product over a field forces the polynomial factors to be constant. The derivative check works at every prime. |
| Corollary 1.4 | [`prime_equal_lengths`, `prime_triple_product`](ModularHyperbolas/Prime.lean) | From `UnitBound`, for nonempty intervals. The product set uses pointwise multiplication of finite sets. |
| §§2.5–3 | [`vanish_on_product`, `support_of_lifts`](ModularHyperbolas/Support.lean) | A fixed exceptional polynomial and coefficient grids imply a nonzero equation in one block. |
| §3 | [`repetitionCost_of_geometry`](ModularHyperbolas/Repetition.lean), [`uniformSupport_of_cost`](ModularHyperbolas/LocalSupport.lean) | Uses numerical lift bounds and the height hypothesis. The model, chart, discrepancy and local comparison data are inputs. |
| §§3, 7 | [`crt_sites`](ModularHyperbolas/ChineseRemainder.lean), [`StrictBox.center`](ModularHyperbolas/Center.lean) | Coefficientwise CRT with degree control, and centering before height estimates. |
| §§10–11 | [`sequence_of_no_uniform_bound`](ModularHyperbolas/Extraction.lean), [`strict_of_noLargeSupported`](ModularHyperbolas/Strict.lean) | Extracts a growing sequence on failure of uniformity and applies the support estimate. |
| §11 | [`partition_bound`](ModularHyperbolas/Partition.lean), [`weighted_of_strict`](ModularHyperbolas/Endpoint.lean) | Balanced bisection and proportional charging give factor 3 in place of 4. The exponent loss is absorbed into $M^\varepsilon$. |

## Geometry, contacts and applications

| Source | Declaration and file | Scope and outstanding hypotheses |
| --- | --- | --- |
| Lemma 4.1 | [`minimal_family`, `MinimalFamily.rational_equations`](ModularHyperbolas/Minimal.lean) | Minimization and sparse intersections use `SupportTheory`. Rational set-theoretic descent additionally uses separation. Bézout, the reduced model and the base family remain open. |
| Lemma 4.2 | [`eventually_avoid_lifts`](ModularHyperbolas/Avoidance.lean) | Chooses distinct sites and bounded lifts from sparse zeros and a nonvanishing witness. Spreading out a dense open is separate. |
| §5 | [`Collision.Sample.select`, `no_collision_family`](ModularHyperbolas/Collision.lean) | Repeated Bertrand intervals give a bounded-ratio prime range. The diagonal model, sample data, relative positivity and height estimates remain inputs. |
| §6 | [`incidence_cuts`, `dominant_normalized`](ModularHyperbolas/Interpolation.lean) | Finite incidence cuts in a Noetherian space and dominance given explicit dimension and normalization inputs. Constructing the curve by the surface minimal model program remains open. |
| §§7, 10 | [`IncidenceModel.cost`, `no_fibre_powers`](ModularHyperbolas/Comparison.lean) | Chooses rational errors and a large fibre power before the lift constants. Assumes the threshold and model construction, coefficient expansions, height comparisons and simultaneous lifts. |
| Lemma 8.1 | [`contact_psd`](ModularHyperbolas/Contact.lean), [`contact_matrix`](ModularHyperbolas/GaussContact.lean) | The polynomial theorem uses $|x|=\exp(-v(x))$. Disc labels give zero contact between discs. Depth is capped at $m$, which preserves stopped contacts, including at coincident points. |
| Lemma 8.2 | [`choosing_fixed_sites`](ModularHyperbolas/Anchors.lean), [`eventually_gap`](ModularHyperbolas/LargeR.lean) | The fixed set has size at most $(A-1)(\lceil A\log r\rceil+1)$. A second result supplies the large-power inequality with the manuscript's budget. |
| §9, discs | [`centered_scale`, `disc_inputs`](ModularHyperbolas/Discs.lean) | Coefficient normalization, disjoint affine root counts and nonvanishing from reduction. Maximality for pointwise integrality and the geometric charts remain open. |
| §9, diagonals | [`diagonal_divisibility`](ModularHyperbolas/Diagonals.lean) | Derives divisibility by $Q^k$ given local minor presentations and rank bounds. The presentations and differential rank bounds still require geometry. |
| §§9–10 | [`strictMotion_of_expansions`](ModularHyperbolas/Motion.lean), [`divisor_bound_of_strict`](ModularHyperbolas/Order.lean) | Bounds a given ultrametric expansion over all tensor slots, passes to the threshold limit and sums selected rows. The expansion identity, local derivative estimates and contact profiles must be constructed. |
| §12 | [`short_side`, `fibre_cover`](ModularHyperbolas/FourthPower.lean) | For an odd prime, sides at least $p$ and $6M<p^4$, the long-side branch gives a line or a plane with a quadratic and derivative cover. Curve and separated-site counting estimates are separate. |
| Proposition 13.1 | [`Curve.degree_bound`, `supremum_ratio`, `DivisorData.threshold`](ModularHyperbolas/Threefold.lean) | Algebraic independence models generic tuples and gives $2A\le E$, with equality attained. The $3/4$ calculation needs divisor identities, effectivity and an intersection functional. The numerical data are supplied by the companion proof under the stated blowup and class hypotheses. |

The four-variable example quantifies the limitation of the original interpolation argument. The [companion construction](Companion.lean) also gives the conditional product bound in dimension four, by a different argument.
