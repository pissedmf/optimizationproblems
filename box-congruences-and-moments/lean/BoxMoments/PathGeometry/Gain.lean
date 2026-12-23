module

public import BoxMoments.Geometry.Precision
public import BoxMoments.Witness.Integral

/-!
# Local contribution on the open of good reduction

Use only primes at which every site has a nonvanishing witness.
The local order there is the minimum of the orders of the equations
over all sites. In particular every prime power in q is counted in full.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.PathGeometry

open Geometry Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K r q : ℕ}
  {c : Entries Λ → ℤ} {x : Fin r → ι → ℤ}

def common (x : Fin r → ι → ℤ) (c : Entries Λ → ℤ) :=
  univ.gcd fun s : Fin r × Λ => (evaluate Λ c s.2 (x s.1)).natAbs

def clean (K : ℕ) (x : Fin r → ι → ℤ) (c : Entries Λ → ℤ) (p : ℕ) :=
  ∀ i, ∃ b ∈ Witness.tests Λ K, ¬p ∣ (Witness.specialize c (x i) b).natAbs

open Classical in
def localHeight (K : ℕ) (x : Fin r → ι → ℤ) (c : Entries Λ → ℤ) :=
  ∑ p ∈ (common x c).primeFactors, if clean K x c p then
    ((common x c).factorization p : ℝ) * Real.log p else 0

omit [Fintype ι] in
theorem gcd_pos_at {κ : Type*} [Fintype κ] (v : κ → ℕ) (i : κ) (hi : 0 < v i) :
    0 < univ.gcd v := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hd := Finset.gcd_dvd (f := v) (mem_univ i)
  rw [hz,Nat.zero_dvd] at hd
  exact hi.ne' hd

theorem common_pos (i : Fin r) (e : Λ) (h : evaluate Λ c e (x i) ≠ 0) : 0 < common x c := by
  unfold common
  apply gcd_pos_at _ (i,e)
  exact Int.natAbs_pos.mpr h

theorem common_dvd (h : ∀ i j, evaluate Λ c j (fun a => (x i a : ZMod q)) = 0) :
    q ∣ common x c := by
  unfold common
  apply Finset.dvd_gcd
  intro k _
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [evaluate,linear,monomials] using h k.1 k.2

theorem local_bound (hm : 0 < common x c) (hq : 0 < q)
    (hc : ∀ i j, evaluate Λ c j (fun a => (x i a : ZMod q)) = 0)
    (hr : ∀ i, Rigid Λ q K c (x i)) : Real.log q ≤ localHeight K x c := by
  classical
  have hd := common_dvd hc
  rw [log_factors hq hm hd,localHeight]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hpr.pos)
  split
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (((Nat.factorization_le_iff_dvd hq.ne' hm.ne').mpr hd) p)) hl
  next hn =>
    have hpq : ¬p ∣ q := fun h => hn (fun i => Witness.unit (hr i) h)
    rw [Nat.factorization_eq_zero_of_not_dvd hpq,Nat.cast_zero,zero_mul]

end BoxMoments.PathGeometry
