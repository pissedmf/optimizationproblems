module

public import BoxMoments.Normalization.Directions

/-!
# One integral parameter for all nearby evaluations

A common denominator makes every required substitution an
ordinary polynomial substitution, even in positive characteristic.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Normalization

open Scaling

variable {J : Type*} [Fintype J] {ρ : ℚ}

structure Powers (ρ : ℚ) (m : J → ℕ) where
  d : ℕ
  positive : 0 < d
  e : J → ℕ
  relation : ∀ j, (e j:ℝ) = d * Cluster.step ρ (m j)

theorem common (q : J → ℚ) (hq : ∀ j, 0 < q j) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, ∃ n : ℕ, (n:ℝ) = d * (q j:ℝ) := by
  let d := ∏ j, (q j).den
  refine ⟨d,prod_pos (fun j _ => (q j).den_pos),fun j => ?_⟩
  obtain ⟨a,ha⟩ : (q j).den ∣ d := dvd_prod_of_mem _ (mem_univ j)
  have h₀ : 0 ≤ (q j).num := by
    have h₁ := (div_eq_iff (by exact_mod_cast (q j).den_nz : ((q j).den:ℚ) ≠ 0)).mp
      (q j).num_div_den
    have h₂ : 0 ≤ ((q j).num:ℚ) := by rw [h₁]; exact mul_nonneg (hq j).le (Nat.cast_nonneg _)
    exact_mod_cast h₂
  refine ⟨a*(q j).num.toNat,?_⟩
  rw [ha,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (n := (q j).num.toNat),Int.toNat_of_nonneg h₀]
  have hh : ((q j).den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).den_nz
  field_simp

theorem powers (hr : 0 < ρ) {m : J → ℕ} (hm : ∀ j, 0 < m j) :
    Nonempty (Powers ρ m) := by
  let q j := (1+ρ/4)/(m j:ℚ)
  have hq (j) : 0 < q j := div_pos (by positivity) (Nat.cast_pos.mpr (hm j))
  obtain ⟨d,hd,h⟩ := common q hq
  choose e he using h
  refine ⟨⟨d,hd,e,fun j => ?_⟩⟩
  rw [he,Cluster.step,Cluster.R]
  unfold q
  push_cast
  rfl

omit [Fintype J] in
theorem Powers.exact {L : Type*} [Field L] {D : Scale L} {t : L}
    {m : J → ℕ} (P : Powers ρ m) (h : D.Exact (t^P.d) 1) (j : J) :
    D.Exact (t^(P.e j)) (Cluster.step ρ (m j)) := by
  apply Scale.Exact.root P.d P.positive
  rw [← pow_mul,Nat.mul_comm,pow_mul,← P.relation]
  simpa only [mul_one] using h.pow (P.e j)

end BoxMoments.Normalization
