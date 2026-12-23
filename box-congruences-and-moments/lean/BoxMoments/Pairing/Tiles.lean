module

public import BoxMoments.Analysis.Tiling
public import BoxMoments.Pairing.Readings

/-!
# Allocating and tiling two independent lengths

The scale is the maximum of four terms. In particular all estimates
below apply to long intervals with arbitrary shifts.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

def scale₂ (H K m n : ℕ) : ℝ :=
  max (max 1 ((H : ℝ)/m)) (max ((K : ℝ)/n) ((H : ℝ) * K / Nat.lcm m n))

def vol₂ (H K : ℕ) : ℝ := (H : ℝ)*K

variable {q H K : ℕ} [NeZero q] {c d : ZMod q} {A B L R : ℝ}

def BoxBound (c d : ZMod q) (H K : ℕ) (A : ℝ) :=
  ∀ a b : ℤ, ∀ s ⊆ units q a H, ∀ t ⊆ units q b K, ∀ w v : ℤ → ℂ,
    moment s t (reciprocal c) (reciprocal d) w v ≤ A * (mass s w * mass t v)

theorem BoxBound.mono (h : BoxBound c d H K A) (he : A ≤ B) : BoxBound c d H K B :=
  fun _ _ _ hs _ ht w v => (h _ _ _ hs _ ht w v).trans
    (mul_le_mul_of_nonneg_right he (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)))

theorem finite_two (s : Fin 2 → Finset ℤ) (z : Fin 2 → ℤ → ZMod q) (w : Fin 2 → ℤ → ℂ) :
    mixed s z w = moment (s 0) (s 1) (z 0) (z 1) (w 0) (w 1) := by
  simp [mixed,moment,Fin.prod_univ_two]

theorem finite_mass (s : Fin 2 → Finset ℤ) (w : Fin 2 → ℤ → ℂ) :
    weightMass s w = mass (s 0) (w 0) * mass (s 1) (w 1) := by
  simp [weightMass,Fin.prod_univ_two]

theorem tile (hl : 1 ≤ L) (hr : 1 ≤ R) (hL : L ≤ H) (hR : R ≤ K)
    (ha : 0 ≤ A) (h : BoxBound c d ⌊L⌋₊ ⌊R⌋₊ A) :
    BoxBound c d H K (9 * ((H : ℝ)/L * ((K : ℝ)/R)) * A) := by
  intro a b s hs t ht w v
  have hst (i : Fin 2) : ![s,t] i ⊆ units q (![a,b] i) (![H,K] i) := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · exact hs
    · exact ht
  have hlr (i : Fin 2) : 1 ≤ ![L,R] i := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · exact hl
    · exact hr
  have hh (i : Fin 2) : ![L,R] i ≤ sides ![H,K] i := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · exact hL
    · exact hR
  have hb := Tiles.mixed_tile hst hlr hh ![reciprocal c,reciprocal d] ![w,v] ha fun x u hu => by
    rw [finite_two, finite_mass]
    exact h (x 0) (x 1) _ (hu 0) _ (hu 1) w v
  rw [div_mul_div_comm]
  simpa [finite_two,finite_mass,Fintype.card_fin,Fin.prod_univ_two,sides,show (3 : ℝ)^2 = 9 by norm_num]
    using hb

theorem two_scale (H K m n : ℕ) :
    scale (sides ![H,K]) ![m,n] = scale₂ H K m n := by
  have h0 := le_scale (sides ![H,K]) ![m,n] {0}
  have h1 := le_scale (sides ![H,K]) ![m,n] {1}
  have h2 := le_scale (sides ![H,K]) ![m,n] univ
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  simp [vol,sides,hu,joint] at h0 h1 h2
  apply le_antisymm
  · apply scale_le.mpr
    intro J
    rcases (show ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {0,1} by decide) J
      with rfl | rfl | rfl | rfl
    · simp [vol,scale₂]
    · simp [vol,sides,scale₂]
    · simp [vol,sides,scale₂]
    · simp [vol,sides,joint]
      exact (le_max_right ((K : ℝ)/n) ((H : ℝ) * K / Nat.lcm m n)).trans
        (le_max_right (max 1 ((H : ℝ)/m)) _)
  · exact max_le (max_le (scale_ge_one _ _) h0) (max_le h1 h2)

end BoxMoments.Pairing
