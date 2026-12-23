module

public import BoxMoments.Scaling.Residue

/-!
# Largest pole in one finite table of coefficients

The extra entry is one. It accounts for the convention that pole
orders are clipped below at zero, even for an empty block.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Scaling.Scale

variable {L J : Type*} [Field L] {D : Scale L} {b : ℝ} {x : L}

def pad (a : J → L) (j : Option J) := j.elim 1 a

theorem transfer {y : L} {r : ℝ} (h : D.high x r)
    (hle : D.ring.valuation y ≤ D.ring.valuation x) : D.high y r := by
  obtain ⟨u,hu⟩ := (D.ring.valuation_le_iff _ _).mp hle
  have hh := D.mul (D.nonnegative u) h
  rwa [zero_add,hu] at hh

structure Peak (D : Scale L) (a : J → L) where
  g : ℝ
  index : Option J
  positive : 0 ≤ g
  lower : ∀ j, D.high (pad a j) (-g)
  lead : D.Exact (pad a index) (-g)

theorem peak [Fintype J] (D : Scale L) (a : J → L) (hb : 0 ≤ b)
    (h : ∀ j, D.high (a j) (-b)) : Nonempty (D.Peak a) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => D.ring.valuation (pad a j)) univ_nonempty
  have h₁ : D.high (pad a i) (-b) := by
    cases i
    · exact D.lower D.one (by linarith)
    exact h _
  have h₂ : ¬D.high (pad a i) 1 := fun he =>
    D.strict _ zero_lt_one (transfer he (hi none (mem_univ _)))
  obtain ⟨t,ht⟩ := finite h₁ h₂
  have hu (j) : D.high (pad a j) t := transfer ht.high (hi j (mem_univ _))
  have hn : t ≤ 0 := by
    by_contra! hn
    exact D.strict _ hn (hu none)
  exact ⟨⟨-t,i,neg_nonneg.mpr hn,by rw [neg_neg]; exact hu,by rw [neg_neg]; exact ht⟩⟩

variable {a : J → L} (P : D.Peak a)

theorem Peak.get (j : J) : D.high (a j) (-P.g) := P.lower (some j)

theorem Peak.bound {r : ℝ} (h : 0 ≤ r) (ht : ∀ j, D.high (a j) (-r)) : P.g ≤ r := by
  have hi : D.high (pad a P.index) (-r) := by
    cases P.index
    · exact D.lower D.one (by linarith)
    exact ht _
  exact neg_le_neg_iff.mp (P.lead.bound hi)

theorem Peak.attains (hp : 0 < P.g) : ∃ j, D.Exact (a j) (-P.g) := by
  have h := P.lead
  cases hi : P.index with
  | none =>
    rw [hi] at h
    change D.Exact 1 _ at h
    have := h.bound D.one
    linarith
  | some j => rw [hi] at h; exact ⟨j,h⟩

end BoxMoments.Scaling.Scale
