module

public import BoxMoments.Analysis.Graph
public import BoxMoments.Pairing.Strict

/-!
# One round of residue refinement in Proposition 10.2

The size of the exceptional fibres, the number of groups and the maximum
degrees enter separately from the multiplicative growth of the class modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

abbrev Points := Finset (ℤ × ℤ)

def residue (r : ℕ) (x : ℤ) : ZMod r := x

variable {q a b h r : ℕ} {c d : ZMod q} {S T s t : Finset ℤ} {E F : Points} {G B : ℝ}

theorem residue_class (s : Finset ℤ) (i : ZMod r) : InClass (fibre s (residue r) i) r := by
  intro x hx y hy
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- Current state of a branch. Its original two depth parameters never change. -/
structure State (S T : Finset ℤ) (c d : ZMod q) (a b h : ℕ)
    (s t : Finset ℤ) (E : Points) : Prop where
  hd : h ∣ q
  initial : Nat.lcm a b ∣ h
  left : s ⊆ S
  right : t ⊆ T
  first : InClass s h
  second : InClass t h
  level : E ⊆ onLevel (reciprocal c) (reciprocal d) s t a

theorem State.subset (st : State S T c d a b h s t E) : E ⊆ s ×ˢ t :=
  st.level.trans (filter_subset _ _)

theorem State.child (st : State S T c d a b h s t E) (hr : r ∣ q)
    (hh : h ∣ r) (hf : F ⊆ E) (i j : ZMod r) :
    State S T c d a b r (fibre s (residue r) i) (fibre t (residue r) j)
      (fibre F (Prod.map (residue r) (residue r)) (i,j)) := by
  refine ⟨hr, st.initial.trans hh, (filter_subset _ _).trans st.left,
    (filter_subset _ _).trans st.right, residue_class _ _,residue_class _ _, ?_⟩
  intro e he
  exact mem_filter.mpr ⟨graph_cell (hf.trans st.subset) i j he,
    (mem_filter.mp (st.level (hf (mem_filter.mp he).1))).2⟩

def Advances (q h : ℕ) (G B : ℝ) (F : Points) :=
  ∃ r, r ∣ q ∧ h ∣ r ∧ h * G ≤ (r : ℝ) ∧ Sparse F (residue r) (residue r) B

def Layer (c d : ZMod q) (h : ℕ) (E : Points) (G B : ℝ) :=
  ∃ R : Points, R ⊆ E ∧ (∀ u, ((fibre R (phase c d) u).card : ℝ) ≤ B) ∧
    ∃ U : Finset Points, (U.card : ℝ) ≤ B ∧
      E ⊆ R ∪ U.biUnion id ∧ ∀ F ∈ U, F ⊆ E ∧ Advances q h G B F

def Layers (S T : Finset ℤ) (c d : ZMod q) (a b : ℕ) (G B : ℝ) :=
  ∀ h s t E, State S T c d a b h s t E → Layer c d h E G B

variable [NeZero q]

theorem advance_norm {A : ℝ} (st : State S T c d a b h s t E)
    (hf : F ⊆ E) (had : Advances q h G B F) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (w v : ℤ → ℂ)
    (ih : ∀ r : ℕ, h * G ≤ (r : ℝ) → ∀ s t E, State S T c d a b r s t E →
      profNorm E (phase c d) (pairWeight w v) ≤ A * (twoNorm s w * twoNorm t v)) :
    profNorm F (phase c d) (pairWeight w v) ≤ A * B * (twoNorm s w * twoNorm t v) := by
  obtain ⟨r,hr,hh,hg,hsp⟩ := had
  exact graph_profile _ _ _ hb hsp ha fun i j => ih _ hg _ _ _ (st.child hr hh hf i j)

theorem layer_norm {A : ℝ} (st : State S T c d a b h s t E)
    (hl : Layer c d h E G B) (hb : 1 ≤ B) (ha : 1 ≤ A) (w v : ℤ → ℂ)
    (ih : ∀ r : ℕ, h * G ≤ (r : ℝ) → ∀ s t E, State S T c d a b r s t E →
      profNorm E (phase c d) (pairWeight w v) ≤ A * (twoNorm s w * twoNorm t v)) :
    profNorm E (phase c d) (pairWeight w v) ≤ (A * (2*B^2)) * (twoNorm s w * twoNorm t v) := by
  obtain ⟨R,hr,hrc,U,hU,hcov,hall⟩ := hl
  have hn := mul_nonneg (twoNorm_nonneg s w) (twoNorm_nonneg t v)
  have hA := zero_le_one.trans ha
  have hB := zero_le_one.trans hb
  have hh := profNorm_count (phase c d) (pairWeight w v) hb hrc (hr.trans st.subset)
  rw [pair_norm] at hh
  refine (profNorm_remainder _ _ hcov).trans ?_
  have hu := sum_le_card_nsmul U (fun F => profNorm F (phase c d) (pairWeight w v))
    (A * B * (twoNorm s w * twoNorm t v)) fun F hF =>
      advance_norm st (hall F hF).1 (hall F hF).2 hB hA w v ih
  rw [nsmul_eq_mul] at hu
  have hx := hu.trans (mul_le_mul_of_nonneg_right hU (mul_nonneg (mul_nonneg hA hB) hn))
  refine (add_le_add hh hx).trans ?_
  rw [← mul_assoc B (A*B),← add_mul]
  apply mul_le_mul_of_nonneg_right _ hn
  have hab := mul_le_mul_of_nonneg_right ha (sq_nonneg B)
  nlinarith [mul_le_mul_of_nonneg_right hb hB]

end BoxMoments.Pairing
