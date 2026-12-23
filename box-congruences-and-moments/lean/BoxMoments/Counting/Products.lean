module

public import BoxMoments.Counting.PathEndpoint
public import BoxMoments.Polynomial.Clearing

/-!
# Separate factors, modular hyperbolas and distinct products

The two local tests both apply to a product equation with unit target.
The path proof works in all dimensions. The partial-coefficient proof
uses the complementary product directly.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → ℕ} {H : ι → ℕ} {q K : ℕ} {ε A Q : ℝ}

omit [DecidableEq ι] in
theorem volume_le_budget (hd : ∀ i, 0 < d i) (hh : ∀ i, 0 < H i) :
    volume H ≤ budget d (sides H) univ := by
  rw [← show budget (fun _ : ι => 1) (sides H) univ = volume H from budget_one _ _]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
    (fun i _ => pow_le_pow_right₀ (sides_ge_one hh i) (hd i))

theorem fits_rect {L : ι → ℝ} (hl : ∀ i, 1 ≤ L i) (h : budget d L univ ≤ Q) :
    Path.Fits (Grid.rect d) L Q := by
  intro e he
  exact le_trans (prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (hl i)) _)
    (fun i _ => pow_le_pow_right₀ (hl i) (Grid.mem_rect.mp he i))) h

/-- Real lengths with the sharper maximum version of the cost in Corollary 1.2. -/
theorem product_lengths (hd : ∀ i, 0 < d i) (hh : ∀ i, 0 < H i) (hq : 1 < Q) :
    ∃ L : ι → ℝ, (∀ i, 1 ≤ L i) ∧ (∀ i, L i ≤ sides H i) ∧
      budget d L univ ≤ Q ∧ (∏ i, sides H i / L i) ≤ max 1 (budget d (sides H) univ / Q) := by
  let U := budget d (sides H) univ
  have hp (i : ι) : 0 < sides H i := zero_lt_one.trans_le (sides_ge_one hh i)
  by_cases h : U ≤ Q
  · refine ⟨sides H, sides_ge_one hh, fun _ => le_rfl, h, ?_⟩
    simp [fun i => div_self (hp i).ne']
  have hu : Q < U := lt_of_not_ge h
  let t := Real.log Q / Real.log U
  have hq' := zero_lt_one.trans hq
  have hul := Real.log_pos (hq.trans hu)
  have ht : 0 ≤ t := div_nonneg (Real.log_pos hq).le hul.le
  have ht1 : t ≤ 1 := (div_le_one hul).mpr (Real.log_le_log hq' hu.le)
  have hup := hq'.trans hu
  have htq : U^t = Q := by
    rw [Real.rpow_def_of_pos hup, show Real.log U * t = Real.log Q from mul_div_cancel₀ _ hul.ne',
      Real.exp_log hq']
  refine ⟨fun i => sides H i ^ t, fun i => Real.one_le_rpow (sides_ge_one hh i) ht, ?_, ?_, ?_⟩
  · intro i
    simpa using Real.rpow_le_rpow_of_exponent_le (sides_ge_one hh i) ht1
  · rw [budget_power (fun i => (hp i).le)]
    exact htq.le
  · have hm := zero_lt_one.trans_le (volume_ge_one hh)
    calc
      _ = volume H ^ (1-t) := by
        rw [prod_div_distrib, prod_rpow _ _ (fun i => (hp i).le), Real.rpow_sub hm, Real.rpow_one]
        rfl
      _ ≤ U ^ (1-t) := Real.rpow_le_rpow hm.le (volume_le_budget hd hh) (sub_nonneg.mpr ht1)
      _ = U / Q := by rw [Real.rpow_sub hup, Real.rpow_one, htq]
      _ ≤ _ := le_max_right _ _

/-- The counting conclusion common to the two proofs. -/
def ProductBound (d : ι → ℕ) (ε A : ℝ) : Prop :=
  ∀ (q : ℕ), 1 < q → ∀ (P : ι → Polynomial (ZMod q)) (c : ZMod q),
  (∀ i, (P i).Monic) → (∀ i, (P i).natDegree = d i) → IsUnit c →
  ∀ (a : ι → ℤ) (H : ι → ℕ), (∀ i, 0 < H i) →
  ∀ E ⊆ sites a H, (∀ x ∈ E, (∏ i, (P i).eval (x i : ZMod q)) = c) →
    (E.card : ℝ) ≤ A * volume H ^ ε * max 1 (budget d (sides H) univ / (q : ℝ))

theorem products_of_paths (hd : ∀ i, 0 < d i) (h : Path.Tiled (Grid.rect d) K ε A) :
    ProductBound d ε A := by
  intro q hq P c hp he hc a H hH E hs hx
  obtain ⟨L, hl, hh, hu, hr⟩ := product_lengths hd hH (Q := (q : ℝ)) (by exact_mod_cast hq)
  refine (h.bound q hq (fun _ => [Path.productEq P c]) a H L hl hh (fits_rect hl hu) E hs
    (fun x he' => Path.product_good d P c K hd hp he hc x (hx x he'))).trans ?_
  exact mul_le_mul_of_nonneg_left hr (mul_nonneg h.nonneg (Real.rpow_nonneg (volume_nonneg _) _))

theorem product_top {P : ι → Polynomial (ZMod q)} {c : ZMod q} (hd : ∀ i, 0 < d i)
    (hp : ∀ i, (P i).Monic) (he : ∀ i, (P i).natDegree = d i)
    (J : Finset ι) (hJ : J.Nonempty) (x : ι → ℤ) :
    atSite d (Path.productEq P c) J x = ∏ i ∈ Jᶜ, (P i).eval (x i : ZMod q) := by
  change Grid.top d (Grid.separate P - (fun e => c * Grid.separate
    (fun _ : ι => (1 : Polynomial (ZMod q))) e)) _ _ = _
  rw [Grid.top_sub, Grid.top_scale, Grid.top_separate _ _ (fun i => (he i).le),
    Grid.top_separate _ _ (fun _ => by simp)]
  obtain ⟨i, hi⟩ := hJ
  have hz := coeff_eq_zero_of_natDegree_lt
    (p := (1 : Polynomial (ZMod q))) (n := d i) (by simpa using hd i)
  have hz' : (∏ j, if j ∈ J then (1 : Polynomial (ZMod q)).coeff (d j) else
      (1 : Polynomial (ZMod q)).eval (x j)) = 0 := prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi, hz])
  rw [hz', mul_zero, sub_zero, ← univ_inter Jᶜ,
    ← prod_ite_mem]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp [hj, ← he j, (hp j).coeff_natDegree]
  · simp [hj]

theorem products_of_leading (hd : ∀ i, 0 < d i) (h : Leading.Tiled d 1 ε A) :
    ProductBound d ε A := by
  intro q hq P c hp he hc a H hH E hs hx
  obtain ⟨L, hl, hh, hu, hr⟩ := product_lengths hd hH (Q := (q : ℝ)) (by exact_mod_cast hq)
  refine (h.bound q hq (Path.productEq P c) a H L hl hh E hs ?_).trans
    (mul_le_mul_of_nonneg_left hr (mul_nonneg h.nonneg (Real.rpow_nonneg (volume_nonneg _) _)))
  intro x hxe
  constructor
  · rw [atSite, Grid.top_empty, Path.productEq_value _ _ _ (fun i => (he i).le)]
    exact sub_eq_zero.mpr (hx x hxe)
  intro J hJ
  rw [product_top hd hp he J hJ]
  have hp' : IsUnit (∏ i, (P i).eval (x i : ZMod q)) := by rw [hx x hxe]; exact hc
  have hunit := product_unit Jᶜ (fun i => (P i).eval (x i : ZMod q))
    (fun i _ => isUnit_of_dvd_unit (dvd_prod_of_mem (fun j => (P j).eval (x j : ZMod q)) (mem_univ i)) hp')
  rw [conductor_unit hunit, one_mul]
  exact (prod_le_prod_of_subset_of_one_le₀ (subset_univ J)
    (fun i _ => pow_nonneg (zero_le_one.trans (hl i)) _)
    (fun i _ _ => one_le_pow₀ (hl i))).trans hu

def residueProduct (q : ℕ) (x : ι → ℤ) : ZMod q := ∏ i, (x i : ZMod q)

theorem modular_hyperbola (h : ProductBound (fun _ : ι => 1) ε A) (hq : 1 < q)
    {c : ZMod q} (hc : IsUnit c) (a : ι → ℤ) (hh : ∀ i, 0 < H i) :
    ((fibre (sites a H) (residueProduct q) c).card : ℝ) ≤
      A * volume H ^ ε * max 1 (volume H / (q : ℝ)) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (ne_of_gt hq)
  have ht := h q hq (fun _ => X) c (fun _ => monic_X) (fun _ => natDegree_X) hc a H hh
    (fibre (sites a H) (residueProduct q) c) (filter_subset _ _) (fun x hx => by
      simpa only [eval_X, residueProduct] using (mem_filter.mp hx).2)
  rwa [budget_one] at ht

/-- A lower bound for distinct products in the short range, with no division
by a possibly empty input set. -/
theorem distinct_products (h : ProductBound (fun _ : ι => 1) ε A) (hq : 1 < q)
    (a : ι → ℤ) (hh : ∀ i, 0 < H i) (hshort : volume H ≤ q)
    (E : Finset (ι → ℤ)) (hs : E ⊆ sites a H) (hu : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod q)) :
    (E.card : ℝ) ≤ ((E.image (residueProduct q)).card : ℝ) * (A * volume H ^ ε) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [card_eq_sum_card_image (residueProduct q) E, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  have hc : IsUnit (residueProduct q x) := product_unit _ _ fun i _ => hu x hx i
  have ht := modular_hyperbola h hq hc a hh
  rw [max_eq_left ((div_le_one hp).mpr hshort), mul_one] at ht
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) ht

end BoxMoments
