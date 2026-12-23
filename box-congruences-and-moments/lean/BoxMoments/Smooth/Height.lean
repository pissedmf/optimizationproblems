module

public import BoxMoments.Smooth.Avoid

/-!
# The height estimate for the universal smooth incidence

The remaining geometric input for the supporting equation is an
inequality on integer tuples. The exceptional polynomial and the
additive constant are fixed before the modulus and the coefficients.
-/

@[expose] public section

noncomputable section

open Filter Finset BoxMoments.Asymptotic BoxMoments.Patch

namespace BoxMoments.Smooth

def height (z : ℤ) := Real.log (max 1 (z.natAbs : ℝ))

def total {d r : ℕ} (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) :=
  (∑ j, height (c j)) + ∑ i, (height (x i).1 + height (x i).2)

/-- The incidence height inequality in the proof of Lemma 9.1.
The variables are the independent integral coefficients and the sites.
Only the site derivatives enter the hypotheses. -/
def IncidenceHeight (d : ℕ) : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ δ : ℝ, 0 < δ →
    ∃ (P : MvPolynomial (Variables (Slot d) (Fin r)) Geo) (C : ℝ), P ≠ 0 ∧
    ∀ (N : ℕ), 1 < N → ∀ (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ),
      (∀ i, satisfies N (equation c) (x i) ∧ smooth N (equation c) (x i)) →
      value P (fun j => c j) (point ∘ x) ≠ 0 →
      (r-1:ℝ) * Real.log N ≤ (1+δ) * total c x + C

theorem height_bound {m : ℕ} {z : ℤ} (hm : 0 < m) (hz : z.natAbs ≤ m) :
    height z ≤ Real.log m :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le (Nat.one_le_cast.mpr hm) (Nat.cast_le.mpr hz))

theorem interval_height {m : ℕ} {z : ℤ} (hm : 0 < m) (hz : z ∈ interval 0 m) :
    height z ≤ Real.log m := by
  rw [interval,mem_Ico] at hz
  exact height_bound hm (by omega)

theorem total_bound {B : Problem} {d D r : ℕ} {γ : ℝ} (h : B.Valid d γ)
    {c : Slot d → ℤ} {x : Fin r → ℤ × ℤ}
    (hc : ∀ j, (c j).natAbs ≤ (D+1)*B.N) (hx : ∀ i, x i ∈ B.shifted) :
    total c x ≤ (Fintype.card (Slot d):ℝ) * Real.log ((D:ℝ)+1) +
      (Fintype.card (Slot d) + (r:ℝ)*(1-γ)) * Real.log B.N := by
  have hn : 0 < B.N := Nat.one_pos.trans h.large
  have h₁ : (∑ j, height (c j)) ≤ ∑ _j : Slot d, Real.log (((D+1)*B.N : ℕ):ℝ) :=
    sum_le_sum fun i _ => height_bound (by positivity) (hc i)
  have h₂ : (∑ i, (height (x i).1 + height (x i).2)) ≤
      ∑ _i : Fin r, ((1-γ) * Real.log B.N) := by
    apply sum_le_sum
    intro i _
    have hi := mem_product.mp (B.shifted_box h (hx i))
    refine (add_le_add (interval_height h.left hi.1) (interval_height h.right hi.2)).trans ?_
    have hl : 0 < (B.H:ℝ) := by exact_mod_cast h.left
    have hr : 0 < (B.K:ℝ) := by exact_mod_cast h.right
    rw [← Real.log_mul hl.ne' hr.ne',← Real.log_rpow (by positivity : 0 < (B.N:ℝ))]
    exact Real.log_le_log (mul_pos hl hr) h.short
  apply (add_le_add h₁ h₂).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one]
  rw [Real.log_mul (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem sites_choice (k : ℕ) {γ : ℝ} (hg : 0 < γ) :
    ∃ r : ℕ, 3 ≤ r ∧ (1+γ/2)*((k:ℝ)+r*(1-γ)) + 1 ≤ (r:ℝ)-1 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 3 (2*((1+γ/2)*(k:ℝ)+2)/γ))
  have hh := (max_lt_iff.mp hr).1
  have hi := (div_lt_iff₀ hg).mp (max_lt_iff.mp hr).2
  have hn : (0:ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨r,by exact_mod_cast hh.le,?_⟩
  nlinarith [mul_nonneg hn (sq_nonneg γ)]

theorem support {d : ℕ} (h : IncidenceHeight d) : SupportSupply d := by
  intro γ hg
  let k := Fintype.card (Slot d)
  obtain ⟨r,hr,he⟩ := sites_choice k hg
  obtain ⟨P,C,hp,hh⟩ := h r hr (γ/2) (by positivity)
  obtain ⟨D,hs⟩ := sections P
  let a := (1+γ/2) * (k * Real.log ((D:ℝ)+1)) + C
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (Real.exp a)
  refine ⟨D,N₀,fun B hn hv => ?_⟩
  by_contra ht
  let G := shift B.a B.b B.G
  let s := fun j => lifts B.N D (table d G j)
  have hN := Nat.one_pos.trans hv.large
  obtain ⟨c,x,hc,hx,ho⟩ := avoid hp hs ht (s := s)
    (fun j => by unfold s; rw [lifts_card hN]; omega)
  have hm := hh B.N hv.large c x (fun i =>
    lift_sites ((shift_degree _ _ _).trans hv.degree)
      (fun j => (lifts_mem hN (hc j)).1) _ (shift_sites B hv _ (hx i))) ho
  have hu := total_bound (D := D) hv (fun j => (lifts_mem hN (hc j)).2) hx
  have hl : a < Real.log B.N := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (h₀.trans_le (Nat.cast_le.mpr hn))
  have hn' := Real.log_nonneg (Nat.one_le_cast.mpr hv.large.le)
  have hf := mul_le_mul_of_nonneg_right he hn'
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+γ/2 by positivity)
  unfold a at hl
  unfold k at hl hf
  linarith only [hl,hf,hw,hm]

end BoxMoments.Smooth
