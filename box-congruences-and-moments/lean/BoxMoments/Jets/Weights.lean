module

public import BoxMoments.Poles.Blocks

/-!
# Weighted limits using a single ordinary projective space

Take a root of each coordinate of the prescribed positive weight.
A point at infinity in the resulting ordinary space gives a weighted
limit. The construction is valid in positive characteristic as well.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets

open Poles

variable {k J : Type*} [Field k] [Fintype J]

def join (t : k) (x : J → k) : Option J → k
  | none => t
  | some j => x j

def scale (w : J → ℕ) (t : k) (x : J → k) := join t fun j => t ^ w j * x j

structure Boundary (w : J → ℕ) (S : Set (J → k)) (y : J → k) : Prop where
  unit : ∃ j, y j = 1
  relations : ∀ P : MvPolynomial (Option J) k,
    (∀ x ∈ S, ∀ t, eval (scale w t x) P = 0) → eval (join 0 y) P = 0

abbrev shape (J : Type*) [Fintype J] := fun _ : Unit => Fintype.card J

def readBlock (w : J → ℕ) (x : Vector (shape J) k) (j : J) :=
  x () (Fintype.equivFin J j) ^ w j

def chart (w : J → ℕ) (j : Option J) : MvPolynomial (Slots (shape J)) k :=
  match j with
  | none => X ⟨(),none⟩
  | some i => X ⟨(),some (Fintype.equivFin J i)⟩ ^ w i

theorem chart_eval (w : J → ℕ) (z : Slots (shape J) → k) :
    eval z ∘ chart w = join (den z ()) (readBlock w (num z)) := by
  funext j
  cases j <;> simp [chart,join,readBlock,num,den]

theorem chart_scale (w : J → ℕ) (x : Vector (shape J) k) (s : Unit → k) :
    eval (scaled x s) ∘ chart w = scale w (s ()) (readBlock w x) := by
  rw [chart_eval]
  funext j
  cases j <;> simp [join,readBlock,num,den,scale,scaled,mul_pow]

variable [IsAlgClosed k]

theorem lift_infinite {w : J → ℕ} (hw : ∀ j, 0 < w j) {S : Set (J → k)} (hS : S.Infinite) :
    (readBlock w ⁻¹' S).Infinite := by
  have hs : Function.Surjective (readBlock (k := k) w) := by
    intro x
    choose u hu using fun j => IsAlgClosed.exists_pow_nat_eq (x j) (hw j)
    refine ⟨fun _ i => u ((Fintype.equivFin J).symm i),?_⟩
    funext j
    simp [readBlock,hu]
  intro hf
  exact hS (by simpa only [Set.image_preimage_eq _ hs] using hf.image (readBlock w))

theorem boundary {w : J → ℕ} (hw : ∀ j, 0 < w j) {S : Set (J → k)} (hS : S.Infinite) :
    ∃ y, Boundary w S y := by
  obtain ⟨z,hz⟩ := Poles.limit (lift_infinite hw hS)
  obtain ⟨⟨⟩,h0⟩ := hz.infinity
  refine ⟨readBlock w (num z),⟨?_,fun P hp => ?_⟩⟩
  · obtain ⟨_|i,hi⟩ := hz.marked ()
    · exact (zero_ne_one (h0.symm.trans hi)).elim
    refine ⟨(Fintype.equivFin J).symm i,?_⟩
    simp [readBlock,num,hi]
  have hh (v : Slots (shape J) → k) :
      eval v (aeval (chart w) P) = eval (eval v ∘ chart w) P := by
    have h := comp_aeval_apply (chart w) (aeval v) P
    simp only [aeval_eq_eval] at h
    exact h
  have he := hz.relations (aeval (chart w) P) (by
    intro x hx s
    rw [hh,chart_scale]
    exact hp _ hx _)
  rwa [hh,chart_eval,h0] at he

end BoxMoments.Jets
