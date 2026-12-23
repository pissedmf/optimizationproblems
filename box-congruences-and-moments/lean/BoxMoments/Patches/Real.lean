module

public import BoxMoments.Patches.Step
public import BoxMoments.Patches.Setup

/-!
# Real coefficient control after rescaling

Choose the same minimizing node for both coordinates, using any d+1
retained parameters. No partition at the real critical points is needed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

variable {s : Finset ℤ} {x : ℤ} {d U : ℕ} {P : ℚ[X]} {Q : ℤ[X]}

/-- A node minimizing the product of ordinary distances on d+1 nodes. -/
def Centre (s : Finset ℤ) (d : ℕ) (x : ℤ) :=
  ∃ t ⊆ s, t.card = d+1 ∧ x ∈ t ∧ ∀ y ∈ t, distances abs t x ≤ distances abs t y

theorem centre_exists (h : d < s.card) : ∃ x ∈ s, Centre s d x := by
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show d+1 ≤ s.card from h)
  obtain ⟨x,hx,hm⟩ := t.exists_min_image (distances abs t) (card_pos.mp (by omega))
  exact ⟨x, ht hx, t, ht, hc, hx, hm⟩

def realCost (d : ℕ) := 2^(d+1) * 2^d

theorem centre_bound (hx : Centre s d x) (hP : P.natDegree ≤ d)
    (hv : ∀ y ∈ s, |P.eval (y : ℚ) - P.eval (x : ℚ)| ≤ (U : ℚ)) :
    Bounded abs ((P - C (P.eval (x : ℚ))).comp (affine x (step s x))) (↑(realCost d * U) : ℚ) := by
  obtain ⟨t,ht,htc,hx,hm⟩ := hx
  have hd : (P - C (P.eval (x : ℚ))).natDegree < t.card :=
    ((natDegree_sub_le _ _).trans (max_le hP (by simp))).trans_lt (by omega)
  have hR (j : ℤ) (hj : j ∈ t.erase x) : |(step s x : ℚ)| ≤ |(x : ℚ)-j| :=
    step_real (mem_erase.mpr ⟨(mem_erase.mp hj).1, ht (mem_of_mem_erase hj)⟩)
  have ha (j : ℤ) (_ : j ∈ t) : |(x : ℚ)-j| ≤ majorant abs x |(step s x : ℚ)| j :=
    le_max_right _ _
  have h := interpolate_bound real_addition hx hm hR ha le_rfl hd
    (B := (U : ℚ)) (fun j hj => by rw [eval_sub, eval_C]; exact hv j (ht hj))
  refine h.weaken (le_of_eq ?_)
  rw [htc, Nat.add_sub_cancel, realCost]
  push_cast
  ring

def liftQ (Q : ℤ[X]) : ℚ[X] := Q.map (Int.castRingHom ℚ)

theorem lift_degree (Q : ℤ[X]) : (liftQ Q).natDegree = Q.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q

theorem lift_coeff (Q : ℤ[X]) (i : ℕ) : (liftQ Q).coeff i = (Q.coeff i : ℚ) :=
  coeff_map _ _

theorem lift_eval (Q : ℤ[X]) (z : ℤ) : (liftQ Q).eval (z : ℚ) = ↑(Q.eval z) :=
  eval_map_apply (Int.castRingHom ℚ) _

theorem small_of_lift (hd : (liftQ Q).natDegree ≤ d) (h : Bounded abs (liftQ Q) U) :
    Small Q d U := by
  rw [lift_degree] at hd
  refine ⟨hd, fun i => ?_⟩
  have hi := h i
  rw [lift_coeff, ← Int.cast_abs, ← Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem centre_small (hx : Centre s d x) (hP : P.natDegree ≤ d)
    (hv : ∀ y ∈ s, |P.eval (y : ℚ) - P.eval (x : ℚ)| ≤ (U : ℚ))
    (hQ : liftQ Q = P.comp (affine x (step s x))) :
    Small (Q - C (Q.eval 0)) d (realCost d * U) := by
  have he : liftQ (Q - C (Q.eval 0)) = (P - C (P.eval (x : ℚ))).comp (affine x (step s x)) := by
    have h0 : (↑(Q.eval 0) : ℚ) = P.eval (x : ℚ) := by
      rw [← lift_eval, hQ, eval_comp]
      simp [affine]
    rw [sub_comp, C_comp]
    simp only [liftQ, Polynomial.map_sub, map_C, Int.coe_castRingHom] at hQ ⊢
    rw [hQ,h0]
  apply small_of_lift
  · rw [he]
    exact (degree_change _ _ _).trans ((natDegree_sub_le _ _).trans (max_le hP (by simp)))
  · rw [he]
    exact centre_bound hx hP hv

end BoxMoments.Patch
