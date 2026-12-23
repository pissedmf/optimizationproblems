module

public import BoxMoments.Incidence.Model

/-!
# The incidence height bound from (V) on the fixed model

The exceptional polynomial and all constants are chosen before the
integer points and modulus. At primes of the modulus we use the
Jacobian chart supplied by the actual gradient at that prime.
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial

namespace BoxMoments.Incidence

open Geometry Smooth Asymptotic Patch

variable {pairs : FixedPair → Prop} {d n : ℕ} {δ : ℝ}

def Valid {r : ℕ} (z : Input d r) (N : ℕ) :=
  ∀ i, satisfies N (equation z.1) (z.2 i) ∧ Patch.smooth N (equation z.1) (z.2 i)

variable (M : Model pairs d n)

theorem Model.exception :
    ∃ C : ℝ, ∀ (z : M.U) (N : ℕ), 1 < N → Valid z.val N →
      Real.log N ≤ M.exceptional.height z + C := by
  obtain ⟨C,_,hc⟩ := M.exceptional.lower M.frames
  refine ⟨C,fun z N hn h => hc z N (Nat.zero_lt_of_lt hn) ?_ ?_⟩
  · intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    exact exists_chart h (Nat.prime_of_mem_primeFactors hp) hd (by simpa using hd)
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact satisfies_at (fun i => (h i).1) (dvd_refl N) i

theorem Model.truncated_count (z : M.U) :
    M.Y.datum.count (M.point z) ≤ ∑ p ∈ M.boundary, Real.log p := by
  change ∑ p ∈ M.Y.contacts (M.point z), Real.log p ≤ _
  apply sum_le_sum_of_subset_of_nonneg (M.integral z)
  intro p _ _
  by_cases hp : p = 0
  · simp [hp]
  exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp))

include M in
theorem Model.estimate (hv : ∀ X, pairs X → X.inequality) (hδ : 0 < δ) :
    ∃ (P : MvPolynomial (Vars d (n+1)) Geo) (C : ℝ), P ≠ 0 ∧
      ∀ z : Input d (n+1), ∀ N : ℕ, 1 < N → Valid z N → affine P z ≠ 0 →
      (n : ℝ)*Real.log N ≤ (1+δ)*Smooth.total z.1 z.2 + C := by
  obtain ⟨A,hA,ha⟩ := Metrics.bound M.image
  have hap := zero_lt_one.trans_le hA
  obtain ⟨η,hη,he⟩ := exists_rat_btwn (show 0 < δ/A by positivity)
  obtain ⟨C,hC⟩ := (FixedPair.truncated_iff pairs).mpr hv
    M.Y.datum ⟨_,M.allowed,rfl⟩ η (by exact_mod_cast hη)
  obtain ⟨P,hP,hp⟩ := M.dense _ hC
  obtain ⟨B,hb⟩ := M.exception
  let b := ∑ p ∈ M.boundary, Real.log p
  refine ⟨P,b + (η : ℝ)*(A+M.B) + C + M.B + n*B,hP,fun z N hN hz hn => ?_⟩
  obtain ⟨hu,hh⟩ := hp z hn
  let u : M.U := ⟨z,hu⟩
  have hl := mul_le_mul_of_nonneg_left (hb u N hN hz) (Nat.cast_nonneg n)
  have hf := M.canonical u
  rw [Blowup.order_eq] at hf
  have hm := mul_le_mul_of_nonneg_left ((M.ample u).trans
    (add_le_add_left (ha (coordinates u.val)) M.B)) hη.le
  have ht := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hap).mp he).le
    (Metrics.total_nonneg (coordinates u.val))
  have hc : M.Y.datum.count (M.point u) ≤ b := M.truncated_count u
  rw [← total_eq]
  change (n:ℝ)*Real.log N ≤ (1+δ)*Metrics.total (coordinates u.val) + _
  change M.Y.datum.canonical (M.point u) ≤ M.Y.datum.count (M.point u) +
    (η : ℝ) * M.Y.datum.ample (M.point u) + C at hh
  linarith only [hl,hf,hm,ht,hc,hh]

theorem height (hv : ∀ X, pairs X → X.inequality) (hm : Models pairs d) :
    IncidenceHeight d := by
  rintro (_ | n) hr δ hδ
  · omega
  obtain ⟨Y⟩ := hm n (by omega)
  obtain ⟨P,C,hP,h⟩ := Y.estimate hv hδ
  refine ⟨P,C,hP,fun N hN c x hs hx => ?_⟩
  rw [Nat.cast_succ,add_sub_cancel_right]
  exact h (c,x) N hN hs hx

end BoxMoments.Incidence
