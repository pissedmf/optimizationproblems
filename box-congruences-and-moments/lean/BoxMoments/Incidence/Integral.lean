module

public import BoxMoments.Incidence.Gradient

/-!
# Prime-power points on the smooth affine charts

The choice of minor can vary with the prime. It is a unit through
every power of that prime. Repeated sites cause no issue because their
two ambient variables are distinct.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset Algebra

namespace BoxMoments.Incidence

open Smooth Patch

variable {d r p N : ℕ} {c : Slot d → ℤ} {x : Fin r → ℤ × ℤ}

theorem unit (hp : p.Prime) (a : ℕ) {m : ℤ} (h : (m : ZMod p) ≠ 0) :
    IsUnit (m : ZMod (p^a)) := by
  have ht : ¬p ∣ m.natAbs := by
    rwa [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hu := (ZMod.isUnit_iff_coprime _ (p^a)).mpr
    (Nat.Coprime.pow_right a (hp.coprime_iff_not_dvd.mpr ht).symm)
  rcases Int.natAbs_eq m with hh|hh
  · rw [hh,Int.cast_natCast]; exact hu
  rw [hh,Int.cast_neg,Int.cast_natCast]
  exact hu.neg

theorem satisfies_at (h : ∀ i, satisfies N (equation c) (x i)) {m : ℕ} (hm : m ∣ N)
    (j : Fin r) : reduce m c x (equations d r j) = 0 := by
  have hh : ((read c x (equations d r j) : ℤ) : ZMod N) = 0 := by
    rw [read_eqn,cast_sub]
    exact h j
  change ((read c x (equations d r j) : ℤ) : ZMod m) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hm) hh

def through (p a : ℕ) (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) :=
  ∃ k : Fin r → Fin 2,
    let e := select d k
    let F := equations d r
    IsStandardSmoothOfRelativeDimension (Fintype.card (Slot d)+r) ℤ (chart F e) ∧
    ∃ g : chart F e →+* ZMod (p^a), g.comp (projection F e) = reduce (p^a) c x

theorem dimension (k : Fin r → Fin 2) :
    IsStandardSmoothOfRelativeDimension (Fintype.card (Slot d)+r) ℤ
      (chart (equations d r) (select d k)) := by
  have h : Nat.card (Vars d r) - Nat.card (Fin r) = Fintype.card (Slot d) + r := by
    simp [Vars,Variables,Nat.card_eq_fintype_card]
    omega
  rw [← h]
  exact Incidence.smooth _ _

theorem exists_chart (h : ∀ i, satisfies N (equation c) (x i) ∧ Patch.smooth N (equation c) (x i))
    (hp : p.Prime) (hn : p ∣ N) {a : ℕ} (ha : p^a ∣ N) : through p a c x := by
  obtain ⟨k,hk⟩ := on_open (fun i => (h i).2) hp hn
  exact ⟨k,dimension k,factor (satisfies_at (fun i => (h i).1) ha) _ (unit hp a hk)⟩

end BoxMoments.Incidence
