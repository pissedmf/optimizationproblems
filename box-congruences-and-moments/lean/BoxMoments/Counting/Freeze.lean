module

public import BoxMoments.Counting.Leading

/-!
# Freezing the short sides of a box

The surviving variables are a subtype of the original index type.
The proof keeps track of the projected site count, the change in each
partial coefficient and the gain in the nonempty subset budgets.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem keep_sites (A : Finset ι) {a x : ι → ℤ} {H : ι → ℕ} (hx : x ∈ sites a H) :
    keep A x ∈ sites (keep A a) (keep A H) :=
  mem_sites.mpr fun i => mem_sites.mp hx i.val

theorem keep_card {A : Finset ι} {a : ι → ℤ} {H : ι → ℕ} {E : Finset (ι → ℤ)}
    (hs : E ⊆ sites a H) (hf : ∀ i ∉ A, H i = 1) :
    (E.image (keep A)).card = E.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ A
  · exact congrFun he ⟨i, hi⟩
  have ex := mem_interval.mp (mem_sites.mp (hs hx) i)
  have ey := mem_interval.mp (mem_sites.mp (hs hy) i)
  rw [hf i hi] at ex ey
  omega

omit [DecidableEq ι] in
theorem keep_volume (A : Finset ι) {H : ι → ℕ} (hH : ∀ i, 0 < H i) :
    volume (keep A H) ≤ volume H := by
  have he : volume (keep A H) = vol (sides H) A := by
    rw [vol, prod_subtype A (p := fun i => i ∈ A) (fun _ => Iff.rfl)]
    rfl
  rw [he]
  exact vol_mono (sides_ge_one hH) (subset_univ A)

namespace Leading

/-- Sides above the freezing threshold. -/
def active (H : ι → ℕ) (τ : ℝ) := univ.filter fun i => volume H ^ τ < sides H i

/-- Side lengths before rounding down. -/
def cut (H : ι → ℕ) (τ : ℝ) (i : ι) :=
  if i ∈ active H τ then sides H i ^ (1 - τ) else 1

variable {H : ι → ℕ} {τ γ α K C : ℝ} {d : ι → ℕ}

theorem cut_lower (hH : ∀ i, 0 < H i) (ht : τ ≤ 1) (i : ι) : 1 ≤ cut H τ i := by
  unfold cut
  split
  · exact Real.one_le_rpow (sides_ge_one hH i) (by linarith)
  · exact le_rfl

theorem cut_upper (hH : ∀ i, 0 < H i) (ht : 0 ≤ τ) (i : ι) :
    cut H τ i ≤ sides H i := by
  unfold cut
  split
  · simpa using Real.rpow_le_rpow_of_exponent_le (sides_ge_one hH i) (show 1 - τ ≤ 1 by linarith)
  · exact sides_ge_one hH i

theorem cut_frozen (H : ι → ℕ) (τ : ℝ) (i : ι) (hi : i ∉ active H τ) :
    Tiles.width (cut H τ) i = 1 := by simp [Tiles.width, cut, hi]

theorem cut_cost (hH : ∀ i, 0 < H i) (ht : 0 ≤ τ) :
    (∏ i, sides H i / cut H τ i) ≤ volume H ^ ((Fintype.card ι : ℝ) * τ + τ) := by
  have hM := volume_ge_one hH
  have hMp : 0 < volume H := zero_lt_one.trans_le hM
  have hp (i : ι) : 0 < sides H i := zero_lt_one.trans_le (sides_ge_one hH i)
  calc
    _ ≤ ∏ i, volume H ^ τ * sides H i ^ τ := by
      refine prod_le_prod₀ (fun i _ => div_nonneg (hp i).le ?_) (fun i _ => ?_)
      · unfold cut
        split <;> first | exact zero_le_one | exact Real.rpow_nonneg (hp i).le _
      · have hh := Real.one_le_rpow (sides_ge_one hH i) ht
        have hv := Real.one_le_rpow hM ht
        rw [cut]
        split_ifs with hi
        · rw [Real.rpow_sub (hp i), Real.rpow_one, div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (hp i).ne']
          exact le_mul_of_one_le_left (zero_le_one.trans hh) hv
        · rw [div_one]
          have he : sides H i ≤ volume H ^ τ := le_of_not_gt fun hx =>
            hi (mem_filter.mpr ⟨mem_univ _, hx⟩)
          exact he.trans (le_mul_of_one_le_right (zero_le_one.trans hv) hh)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_rpow _ _ (fun i => (hp i).le),
        Real.rpow_add hMp, mul_comm (Fintype.card ι : ℝ), Real.rpow_mul_natCast hMp.le]
      rfl

/-- Numeric absorption of the comparison constant by shrinking one large side. -/
theorem strict_gain {M U M' U' v : ℝ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hM' : 0 ≤ M') (hU' : 0 ≤ U') (hv : 0 ≤ v) (ht : 0 ≤ τ)
    (hg : γ + γ = τ * τ) (hgg : 0 ≤ γ) (hc : C ≤ M ^ γ) (hu : M ^ τ ≤ U)
    (hm : M' ≤ M) (hs : U' ≤ U ^ (1 - τ)) (hh : U ≤ C * v) :
    M' ^ γ * U' ≤ v := by
  have hp := zero_lt_one.trans_le hM
  have hq := zero_lt_one.trans_le hU
  have hpow : M ^ γ * C ≤ U ^ τ := by
    calc
      _ ≤ M ^ γ * M ^ γ := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (M ^ τ) ^ τ := by rw [← Real.rpow_add hp, hg, Real.rpow_mul hp.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hu ht
  calc
    _ ≤ M ^ γ * U ^ (1 - τ) :=
      mul_le_mul (Real.rpow_le_rpow hM' hm hgg) hs hU' (by positivity)
    _ = M ^ γ * U / U ^ τ := by rw [Real.rpow_sub hq, Real.rpow_one, mul_div_assoc]
    _ ≤ v := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ M ^ γ)).trans ?_
      rw [← mul_assoc, mul_comm v]
      exact mul_le_mul_of_nonneg_right hpow hv

theorem cut_budget (hH : ∀ i, 0 < H i) (ht : τ ≤ 1)
    (d : ι → ℕ) (J : Finset (active H τ)) :
    budget (keep (active H τ) d) (sides (keep (active H τ) (Tiles.width (cut H τ)))) J ≤
      budget d (sides H) (expand (active H τ) J) ^ (1 - τ) := by
  rw [← budget_keep, ← budget_power (L := keep (active H τ) (sides H)) (fun _ => Nat.cast_nonneg _)]
  apply budget_le (fun _ => Nat.cast_nonneg _)
  intro i
  have h := Tiles.width_le (cut_lower hH ht) i.val
  rw [cut, ite_eq_left i.property] at h
  exact h

theorem cut_strong {q : ℕ} {c : Coeff ι (ZMod q)} {a x : ι → ℤ}
    (hH : ∀ i, 0 < H i) (hd : ∀ i, 0 < d i) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hg : γ + γ = τ * τ) (hgg : 0 ≤ γ) (hc : C ≤ volume H ^ γ)
    (hx : x ∈ sites a (Tiles.width (cut H τ))) (h : Good d c (sides H) C x) :
    Strong (keep (active H τ) d)
      (Grid.specialize d c (active H τ) (fun i => ((a i + 1 : ℤ) : ZMod q)))
      (keep (active H τ) (Tiles.width (cut H τ))) γ (keep (active H τ) x) := by
  let A := active H τ
  let U := Tiles.width (cut H τ)
  have hu (i : ι) (hi : i ∉ A) : (x i : ZMod q) = ((a i + 1 : ℤ) : ZMod q) := by
    have hex := mem_interval.mp (mem_sites.mp hx i)
    rw [cut_frozen H τ i hi] at hex
    exact congrArg (fun z : ℤ => (z : ZMod q)) (show x i = a i + 1 by omega)
  have eq (J : Finset A) :
      atSite (keep A d) (Grid.specialize d c A (fun i => ((a i + 1 : ℤ) : ZMod q))) J (keep A x) =
        atSite d c (expand A J) x :=
    Grid.top_specialize d c A _ (fun i => (x i : ZMod q)) hu J
  constructor
  · rw [eq, show expand A ∅ = ∅ by simp [expand]]
    exact h.1
  intro J hJ
  rw [eq]
  have hup : ∀ i, 0 < U i := Tiles.width_pos (cut_lower hH ht')
  have hm : volume (keep A U) ≤ volume H :=
    (keep_volume A hup).trans (volume_mono (Tiles.width_le_nat (cut_lower hH ht') (cut_upper hH ht)))
  have hbig : volume H ^ τ ≤ budget d (sides H) (expand A J) := by
    obtain ⟨i, hi⟩ := hJ
    exact (mem_filter.mp i.property).2.le.trans
      (budget_side (sides_ge_one hH) hd (mem_image_of_mem Subtype.val hi))
  have hsmall : ∀ i, 0 < keep A U i := fun i => hup i.val
  exact strict_gain (volume_ge_one hH) (budget_ge_one (sides_ge_one hH) d (expand A J))
    (volume_nonneg (keep A U)) (zero_le_one.trans (budget_ge_one (sides_ge_one hsmall) (keep A d) J))
    (Nat.cast_nonneg _) ht hg hgg hc hbig hm (cut_budget hH ht' d J)
    (h.2 _ (expand_nonempty _ hJ))

end Leading

end BoxMoments
