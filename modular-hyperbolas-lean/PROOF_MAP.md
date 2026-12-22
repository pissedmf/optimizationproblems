# From the manuscript to Lean

All names below are in `ModularHyperbolas`, apart from the independent statement `offset_form` in [Audit.lean](Audit.lean). The main reduction is readable in [Main.lean](ModularHyperbolas/Main.lean). The [umbrella import](ModularHyperbolas.lean) also loads stand-alone results whose geometric applications remain to be connected.

## The logical boundary

The following three questions separate the formal argument from the outstanding work.

1. **Which pairs qualify for (V)?** [FixedPair.lean](ModularHyperbolas/FixedPair.lean) uses actual smooth proper geometrically integral schemes over $\mathbb Q$ and rational sections outside a closed boundary. `FixedPair.truncated_iff` proves that an inequality on these points outside a proper closed set is equivalent to the filter formulation. `FixedPair.of_degree_one` simplifies the degree and discriminant terms. The predicate selecting the pairs still has to enforce projectivity, the reduced simple normal crossings condition, the choice of an ample divisor, genuine Weil heights and the boundary-reduction interpretation of the prime sets. No bridge to the OpenAI library has been checked.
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
| Proposition 13.1 | [`Curve.degree_bound`, `supremum_ratio`, `DivisorData.threshold`](ModularHyperbolas/Threefold.lean) | Algebraic independence models generic tuples and gives $2A\le E$, with equality attained. The $3/4$ calculation needs divisor identities, effectivity and an intersection functional. The compactification is unconstructed. |

No four-variable counting estimate follows from this development.
