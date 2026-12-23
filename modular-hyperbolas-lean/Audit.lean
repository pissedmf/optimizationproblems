module

public import ModularHyperbolas

/-!
# Statement and axiom checks

The outer statement uses offsets as in the manuscript. Its formula does not
use the project's definitions of the box, count, product map, or volume.
The height and geometric inputs are visible in its type.
-/

@[expose] public section

open ModularHyperbolas

/-- Independent statement of the unit-fibre count, conditional on both the
height inequality and the remaining model constructions. -/
theorem offset_form {models : HeightDatum → Prop}
    (hV : TruncatedInequality models)
    (hgeom : ∀ n : ℕ, n = 2 ∨ n = 3 → Geometry models (fun _ : Fin n => 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n = 2 ∨ n = 3 →
      ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
        ∀ c : (ZMod q)ˣ,
          (((Fintype.piFinset fun i => Finset.Ioc (0 : ℤ) (H i : ℤ)).filter
            (fun x => (∏ i, ((a i + x i : ℤ) : ZMod q)) = (c : ZMod q))).card : ℝ) ≤
          C * ((∏ i, H i : ℕ) : ℝ) ^ ε * (1 + ((∏ i, H i : ℕ) : ℝ) / q) := by
  obtain ⟨C, hc, h⟩ := uniform_unit_products hV hgeom ε hε
  refine ⟨C, hc, ?_⟩
  intro n hn q hq a H hH c
  have h' := h n hn q hq a H hH c
  rw [← offset_count] at h'
  simpa only [sites, Pi.zero_apply, zero_add, volume] using h'

#check offset_form
#check local_polynomial_bound
#check balanced_cube
#check prime_triple_product
#check Contact.contact_matrix
#check Threefold.supremum_ratio
#print axioms offset_form
#print axioms ModularHyperbolas.Anchors.greedy
#print axioms ModularHyperbolas.Anchors.choosing_fixed_sites
#print axioms ModularHyperbolas.Anchors.choosing_fixed_sites_of_exists
#print axioms ModularHyperbolas.Support.distinct_sites
#print axioms ModularHyperbolas.Support.avoid_on_fibre
#print axioms ModularHyperbolas.Support.eventually_size_gap
#print axioms ModularHyperbolas.Support.eventually_avoid_lifts
#print axioms ModularHyperbolas.weightedVolume_one
#print axioms ModularHyperbolas.Support.degreeOf_shift_le
#print axioms ModularHyperbolas.Support.map_shift
#print axioms ModularHyperbolas.Support.eval₂Hom_shift
#print axioms ModularHyperbolas.NoPolynomialCurve.shift
#print axioms ModularHyperbolas.LocalConditions.shift
#print axioms ModularHyperbolas.StrictBox.center
#print axioms ModularHyperbolas.crt_polynomial
#print axioms ModularHyperbolas.crt_sites
#print axioms ModularHyperbolas.Collision.candidate_primes
#print axioms ModularHyperbolas.Collision.bad_primes
#print axioms ModularHyperbolas.Collision.good_prime
#print axioms ModularHyperbolas.Collision.large_class
#print axioms ModularHyperbolas.Collision.Sample.select
#print axioms ModularHyperbolas.DiagonalModel.cost
#print axioms ModularHyperbolas.no_collision_family
#print axioms ModularHyperbolas.IncidenceModel.lower
#print axioms ModularHyperbolas.IncidenceModel.cost
#print axioms ModularHyperbolas.no_fibre_powers
#print axioms ModularHyperbolas.Contact.Depth.psd
#print axioms ModularHyperbolas.Contact.matrix_diag
#print axioms ModularHyperbolas.Contact.exists_threshold
#print axioms ModularHyperbolas.Contact.contact_psd
#print axioms ModularHyperbolas.Contact.exists_score
#print axioms ModularHyperbolas.Contact.contact
#print axioms ModularHyperbolas.Contact.separated
#print axioms ModularHyperbolas.mem_sites
#print axioms ModularHyperbolas.card_sites
#print axioms ModularHyperbolas.mem_fibre
#print axioms ModularHyperbolas.small_volume
#print axioms ModularHyperbolas.prime_power_box
#print axioms ModularHyperbolas.cube_volume
#print axioms ModularHyperbolas.balanced_cube
#print axioms ModularHyperbolas.Diagonals.rank_before_quotient
#print axioms ModularHyperbolas.Diagonals.minor_zero
#print axioms ModularHyperbolas.Diagonals.restrictTo_C
#print axioms ModularHyperbolas.Diagonals.restrictTo_X
#print axioms ModularHyperbolas.Diagonals.factor_dvd_sub
#print axioms ModularHyperbolas.Diagonals.factor_dvd_iff
#print axioms ModularHyperbolas.Diagonals.restrictTo_factor_ne_zero
#print axioms ModularHyperbolas.Diagonals.prime_factor
#print axioms ModularHyperbolas.Diagonals.power_product_dvd
#print axioms ModularHyperbolas.Diagonals.product_dvd
#print axioms ModularHyperbolas.Diagonals.minor_dvd
#print axioms ModularHyperbolas.Diagonals.diagonal_divisibility
#print axioms ModularHyperbolas.Discs.comp_degree
#print axioms ModularHyperbolas.Discs.exists_scale
#print axioms ModularHyperbolas.Discs.centered_scale
#print axioms ModularHyperbolas.Discs.disjoint_of_maximal
#print axioms ModularHyperbolas.Discs.affine_root_count
#print axioms ModularHyperbolas.Discs.root_budget
#print axioms ModularHyperbolas.Discs.reduced_ne_zero
#print axioms ModularHyperbolas.Discs.norm_of_reduction
#print axioms ModularHyperbolas.Discs.normalized_norm
#print axioms ModularHyperbolas.Discs.disc_inputs
#print axioms ModularHyperbolas.weighted_of_strict
#print axioms ModularHyperbolas.unit_of_weighted
#print axioms ModularHyperbolas.unit_of_strict
#print axioms ModularHyperbolas.Examples.site_injective
#print axioms ModularHyperbolas.Examples.fibre_eq_image
#print axioms ModularHyperbolas.Examples.enumerate_512
#print axioms ModularHyperbolas.Examples.fibre_512
#print axioms ModularHyperbolas.Examples.count_512
#print axioms ModularHyperbolas.Examples.reduction_512
#print axioms ModularHyperbolas.Examples.wraparound
#print axioms ModularHyperbolas.sequence_of_no_uniform_bound
#print axioms ModularHyperbolas.FixedPair.eventually_iff
#print axioms ModularHyperbolas.FixedPair.truncated_iff
#print axioms ModularHyperbolas.FixedPair.of_degree_one
#print axioms ModularHyperbolas.FixedPair.unit_bound
#print axioms ModularHyperbolas.FourthPower.unitsAt_of_product
#print axioms ModularHyperbolas.FourthPower.linear_dvd
#print axioms ModularHyperbolas.FourthPower.det_dvd
#print axioms ModularHyperbolas.FourthPower.abs_det_le
#print axioms ModularHyperbolas.FourthPower.det_eq_zero
#print axioms ModularHyperbolas.FourthPower.normal_units
#print axioms ModularHyperbolas.FourthPower.quadratic_dvd
#print axioms ModularHyperbolas.FourthPower.plane_quadratic
#print axioms ModularHyperbolas.FourthPower.eval_equation
#print axioms ModularHyperbolas.FourthPower.pderiv_equation
#print axioms ModularHyperbolas.FourthPower.pderiv_twice
#print axioms ModularHyperbolas.FourthPower.equation_degree
#print axioms ModularHyperbolas.FourthPower.pderiv_equation_degree
#print axioms ModularHyperbolas.FourthPower.regular_split
#print axioms ModularHyperbolas.FourthPower.smooth_cover
#print axioms ModularHyperbolas.FourthPower.short_side_fixed
#print axioms ModularHyperbolas.FourthPower.short_side
#print axioms ModularHyperbolas.FourthPower.units_at_base
#print axioms ModularHyperbolas.FourthPower.displacement_spec
#print axioms ModularHyperbolas.FourthPower.small_radii
#print axioms ModularHyperbolas.FourthPower.fibre_cover
#print axioms ModularHyperbolas.Contact.discDepth_self
#print axioms ModularHyperbolas.Contact.discDepth_min
#print axioms ModularHyperbolas.Contact.gauss_contact_formula
#print axioms ModularHyperbolas.Contact.reaches_height
#print axioms ModularHyperbolas.Contact.gauss_contact
#print axioms ModularHyperbolas.Contact.posSemidef_sub_const
#print axioms ModularHyperbolas.Contact.contact_matrix
#print axioms ModularHyperbolas.Interpolation.heightBound_univ
#print axioms ModularHyperbolas.Interpolation.finite_of_heightBound_zero
#print axioms ModularHyperbolas.Interpolation.cut
#print axioms ModularHyperbolas.Interpolation.incidence_cuts
#print axioms ModularHyperbolas.Interpolation.finite_marked_fibre
#print axioms ModularHyperbolas.Interpolation.dim_drop
#print axioms ModularHyperbolas.Interpolation.dense_of_finite_fibre
#print axioms ModularHyperbolas.Interpolation.dominant_evaluation
#print axioms ModularHyperbolas.Interpolation.finite_fibres_of_coordinate
#print axioms ModularHyperbolas.Interpolation.finite_inter_of_separator
#print axioms ModularHyperbolas.Interpolation.finite_same_image
#print axioms ModularHyperbolas.Interpolation.dominant_normalized
#print axioms ModularHyperbolas.Anchors.fixed_sites_within_budget
#print axioms ModularHyperbolas.Anchors.budget_div_tendsto_zero
#print axioms ModularHyperbolas.Anchors.eventually_gap
#print axioms ModularHyperbolas.lift_local
#print axioms ModularHyperbolas.map_unitEquation
#print axioms ModularHyperbolas.unitEquation_degree
#print axioms ModularHyperbolas.unitEquation_partial
#print axioms ModularHyperbolas.unitEquation_smooth
#print axioms ModularHyperbolas.unitEquation_noCurve
#print axioms ModularHyperbolas.unit_local
#print axioms ModularHyperbolas.Support.eval_shift
#print axioms ModularHyperbolas.Support.totalDegree_shift_le
#print axioms ModularHyperbolas.Support.pderiv_shift
#print axioms ModularHyperbolas.Support.shift_ne_zero
#print axioms ModularHyperbolas.Support.mem_smoothSites_shift
#print axioms ModularHyperbolas.Support.transfer_equation
#print axioms ModularHyperbolas.Support.uniformSupport_of_cost
#print axioms ModularHyperbolas.offset_count
#print axioms ModularHyperbolas.last_residue
#print axioms ModularHyperbolas.packing
#print axioms ModularHyperbolas.long_side
#print axioms ModularHyperbolas.noLargeSupported_of_models
#print axioms ModularHyperbolas.strict_of_geometry
#print axioms ModularHyperbolas.weighted_of_geometry
#print axioms ModularHyperbolas.local_polynomial_bound
#print axioms ModularHyperbolas.unit_products
#print axioms ModularHyperbolas.uniform_unit_products
#print axioms ModularHyperbolas.Support.card_geometricSites
#print axioms ModularHyperbolas.Support.mem_retained
#print axioms ModularHyperbolas.Support.retained_affine
#print axioms ModularHyperbolas.Support.minimal_family
#print axioms ModularHyperbolas.Support.rational_separator
#print axioms ModularHyperbolas.Support.rationalLocus_eq
#print axioms ModularHyperbolas.Support.MinimalFamily.rational_equations
#print axioms ModularHyperbolas.Order.Expansion.diagonal_bound
#print axioms ModularHyperbolas.Order.Expansion.quotient_bound
#print axioms ModularHyperbolas.Order.Expansion.comparison
#print axioms ModularHyperbolas.Order.strictMotion_of_expansions
#print axioms ModularHyperbolas.Order.Profile.threshold_spec
#print axioms ModularHyperbolas.Order.Profile.exists_good
#print axioms ModularHyperbolas.Order.select_partners
#print axioms ModularHyperbolas.Order.motion_of_strict
#print axioms ModularHyperbolas.Order.component_order
#print axioms ModularHyperbolas.Order.divisor_bound
#print axioms ModularHyperbolas.Order.divisor_bound_of_strict
#print axioms ModularHyperbolas.partition_bound
#print axioms ModularHyperbolas.prime_equal_lengths
#print axioms ModularHyperbolas.prime_product_set
#print axioms ModularHyperbolas.prime_triple_product
#print axioms ModularHyperbolas.Support.liftedEquation_map
#print axioms ModularHyperbolas.Support.liftedEquation_at_site
#print axioms ModularHyperbolas.Support.log_eq_sum_primeFactors
#print axioms ModularHyperbolas.Support.coordinateHeight_nonneg
#print axioms ModularHyperbolas.Support.coordinateHeight_le
#print axioms ModularHyperbolas.Support.LiftBounds.exceptional
#print axioms ModularHyperbolas.Support.repetitionCost_of_geometry
#print axioms ModularHyperbolas.strict_of_noLargeSupported
#print axioms ModularHyperbolas.StrictBox.card_le
#print axioms ModularHyperbolas.StrictBox.one_le_M
#print axioms ModularHyperbolas.StrictBox.M_le_U
#print axioms ModularHyperbolas.StrictBox.M_le_q
#print axioms ModularHyperbolas.Support.totalDegree_aeval_le
#print axioms ModularHyperbolas.Support.eval_aeval
#print axioms ModularHyperbolas.Support.eq_zero_of_grid
#print axioms ModularHyperbolas.Support.eval_slice
#print axioms ModularHyperbolas.Support.totalDegree_slice_le
#print axioms ModularHyperbolas.Support.vanish_on_product
#print axioms ModularHyperbolas.Support.support_of_repetition
#print axioms ModularHyperbolas.Support.support_of_lifts
#print axioms ModularHyperbolas.Support.equation_of_short_side
#print axioms ModularHyperbolas.Support.mem_exponents
#print axioms ModularHyperbolas.Support.cost_gap
#print axioms ModularHyperbolas.Support.modulus_le_of_cost
#print axioms ModularHyperbolas.Support.support_of_cost
#print axioms ModularHyperbolas.Threefold.card_le_of_mem_adjoin
#print axioms ModularHyperbolas.Threefold.plane_degree_bound
#print axioms ModularHyperbolas.Threefold.second_projection
#print axioms ModularHyperbolas.Threefold.Curve.two_le_degree
#print axioms ModularHyperbolas.Threefold.Curve.degree_bound
#print axioms ModularHyperbolas.Threefold.Curve.degree_line
#print axioms ModularHyperbolas.Threefold.half_mem_ratios
#print axioms ModularHyperbolas.Threefold.greatest_ratio
#print axioms ModularHyperbolas.Threefold.supremum_ratio
#print axioms ModularHyperbolas.Threefold.w_chart
#print axioms ModularHyperbolas.Threefold.u_chart
#print axioms ModularHyperbolas.Threefold.sum_pencils
#print axioms ModularHyperbolas.Threefold.DivisorData.log_multiple_not_mem
#print axioms ModularHyperbolas.Threefold.DivisorData.least_admissible
#print axioms ModularHyperbolas.Threefold.DivisorData.threshold
#print axioms ModularHyperbolas.Threefold.DivisorData.interpolation_gap
#print axioms ModularHyperbolas.Threefold.DivisorData.obstruction
