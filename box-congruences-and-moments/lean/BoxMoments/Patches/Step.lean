module

public import BoxMoments.Patches.Thin
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# The common parameter step

With integral nodes, the gcd of the differences from one base node has
exactly the required local sizes. The base node can be chosen independently
of the finite-place conditions.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

def step (s : Finset ℤ) (x : ℤ) := s.gcd (fun y => y-x)

def reindex (s : Finset ℤ) (x y : ℤ) := (y-x) / step s x

variable {s : Finset ℤ} {x y : ℤ} {p : ℕ} {P : ℚ[X]} {B : ℚ}

theorem step_dvd (hy : y ∈ s) (x : ℤ) : step s x ∣ y-x :=
  gcd_dvd (f := fun y => y-x) hy

theorem recover_node (hy : y ∈ s) (x : ℤ) :
    x + step s x * reindex s x y = y := by
  rw [reindex, Int.mul_ediv_cancel' (step_dvd hy x), add_sub_cancel]

theorem reindex_inj (s : Finset ℤ) (x : ℤ) : Set.InjOn (reindex s x) s := by
  intro y hy z hz he
  exact (recover_node hy x).symm.trans ((congrArg (x + step s x * ·) he).trans (recover_node hz x))

theorem affine_node (hy : y ∈ s) (x : ℤ) :
    (affine x (step s x)).eval (reindex s x y : ℚ) = (y : ℚ) := by
  rw [affine,eval_add,eval_mul,eval_C,eval_C,eval_X,← Int.cast_mul,← Int.cast_add,recover_node hy]

theorem step_real (hy : y ∈ s.erase x) : |(step s x : ℚ)| ≤ |(x : ℚ)-y| := by
  have h := Int.natAbs_le_of_dvd_ne_zero (step_dvd (mem_of_mem_erase hy) x)
    (sub_ne_zero.mpr (mem_erase.mp hy).1)
  rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
    ← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.ofNat_le]
  exact h

theorem step_local [Fact p.Prime] (hx : x ∈ s) (hs : 1 < s.card)
    (h : (s : Set ℤ).Pairwise (Joined p P B)) :
    Bounded (padicNorm p) (P.comp (affine x (step s x))) B := by
  obtain ⟨y,hy,hmax⟩ := (s.erase x).exists_max_image (distAt p x)
    (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  have hn : x ≠ y := (mem_erase.mp hy).1.symm
  have hj := h hx (mem_of_mem_erase hy) hn
  refine hj x (by simp [distAt,padicNorm.nonneg]) _ ?_
  have hr : distAt p x y = (p : ℚ) ^ (-(padicValInt p (x-y) : ℤ)) := by
    rw [distAt, ← Int.cast_sub, padicNorm.eq_zpow_of_ne_zero
      (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn)), padicValRat.of_int]
  rw [hr, ← padicNorm.dvd_iff_norm_le]
  refine dvd_gcd fun z hz => ?_
  rcases eq_or_ne z x with rfl | hn'
  · simp
  rw [padicNorm.dvd_iff_norm_le,Int.cast_sub,← hr]
  exact (distAt_symm p z x).le.trans (hmax z (mem_erase.mpr ⟨hn',hz⟩))

theorem affine_degree (a r : ℚ) : (affine a r).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem degree_change (P : ℚ[X]) (a r : ℚ) :
    (P.comp (affine a r)).natDegree ≤ P.natDegree :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (affine_degree a r)).trans_eq (mul_one _))

end BoxMoments.Patch
