module

public import BoxMoments.Patches.PowerCurve

/-!
# Selecting distinct values and bounding a patch
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

theorem representatives {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    ∃ t ⊆ s, Set.InjOn f t ∧ t.card = (s.image f).card := by
  obtain ⟨t, ht, hinj, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) (s : Set α)
    (s.image f) (by rw [coe_image]; exact Set.surjOn_image _ _)
  exact ⟨t, ht, hinj, by rw [← he, card_image_of_injOn hinj]⟩

variable {N b c U V D A : ℕ} {u : ℤ} {s : Finset (ℤ × ℤ)}

theorem unit_nonzero (hn : 1 < N) {x : ℤ} (hx : IsUnit (x : ZMod N)) : x ≠ 0 := by
  let : Fact (1 < N) := ⟨hn⟩
  intro h
  rw [h,Int.cast_zero] at hx
  exact hx.ne_zero rfl

theorem positive_sides (hn : 1 < N)
    (hs : ∀ z ∈ s, admissible N b c U V u z) (h : s.Nonempty) :
    0 < U ∧ 0 < V := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨h1,h2,h3,h4,_⟩ := hs z hz
  have hx := unit_nonzero hn h3
  have hy := unit_nonzero hn h4
  omega

theorem full_bound {P : ℤ[X]} (hU : 0 < U)
    (hp : Small (P - C (P.eval 0)) D (A * (2*U+1))) (h0 : (P.eval 0).natAbs ≤ U) :
    Small P D ((3*A+1) * U) := by
  apply restore hp
  · calc
      _ ≤ A * (3*U) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (3*A+1) * U := by nlinarith
  · exact h0.trans (Nat.le_mul_of_pos_left U (by omega))

theorem patch_card_le (hn : 1 < N)
    (hs : ∀ z ∈ s, admissible N b c U V u z) (hinj : Set.InjOn (ratio b c) s)
    (W : (powerProblem N b c U V u s).Piece D A)
    (hM : factor b c D * (3*A+1)^2 * U * V < N) : W.T.card ≤ 1 := by
  have hz := hs _ (W.included 0 W.origin)
  obtain ⟨hU,hV⟩ := positive_sides hn hs ⟨_, W.included 0 W.origin⟩
  have hp := full_bound hU W.first hz.1
  have hq := full_bound hV W.second hz.2.1
  have h0 : IsUnit ((W.P.coeff 0 : ℤ) : ZMod N) := by
    rw [coeff_zero_eq_eval_zero]
    exact hz.2.2.1
  have he : reduce N W.P ^ b = C (u : ZMod N) * reduce N W.Q ^ c :=
    power_mod (N := N) (u := u) W.main
  have hM' : factor b c D * ((3*A+1)*U) * ((3*A+1)*V) < N := by
    convert hM using 1
    ring
  have hq' (x : ℤ) (hx : x ∈ W.T) : W.Q.eval x ≠ 0 :=
    unit_nonzero hn (hs _ (W.included _ hx)).2.2.2.1
  apply card_le_one.mpr
  intro x hx y hy
  exact W.distinct hx hy (hinj (W.included _ hx) (W.included _ hy)
    (constant_on_patch hn hp hq hM' he h0 (hq' x hx) (hq' y hy)))

end BoxMoments.Patch
