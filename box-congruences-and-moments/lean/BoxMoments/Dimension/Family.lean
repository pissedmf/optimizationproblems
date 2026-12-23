module

public import BoxMoments.Dimension.Tests

/-!
# One affine family mapping to several solution sets

The equations fixed on the source family are charged once. Pull back
the finitely many further equations from each target and use finite
fibres to obtain a finite cut on the original affine family.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Dimension

structure Family (k : Type*) [Field k] where
  vars : ℕ
  ideal : Ideal (MvPolynomial (Fin vars) k)
  origin : Fin vars → k
  through : origin ∈ zeroLocus k ideal
  count : ℕ
  equations : Fin count → MvPolynomial (Fin vars) k
  fixed : ∀ j, eval origin (equations j) = 0

namespace Family

variable {k : Type*} [Field k] (D : Family k)

def locus := {x ∈ zeroLocus k D.ideal | ∀ j, eval x (D.equations j) = 0}

def dimension := (atIdeal D.ideal D.origin).height

theorem mem : D.origin ∈ D.locus := ⟨D.through,D.fixed⟩

end Family

variable {k I : Type*} [Field k] {σ : I → Type*} {D : Family k}

def readAll (P : ∀ i, σ i → MvPolynomial (Fin D.vars) k) (z : Fin D.vars → k) :=
  fun i j => eval z (P i j)

structure Projection (D : Family k) (V : ∀ i, Set (σ i → k)) (a : ∀ i, σ i → k) where
  coord : ∀ i, σ i → MvPolynomial (Fin D.vars) k
  origin : readAll (D := D) coord D.origin = a
  image : ∀ z ∈ D.locus, ∀ i, readAll (D := D) coord z i ∈ V i
  fibres : ∀ b, {z ∈ D.locus | readAll (D := D) coord z = b}.Finite

namespace Projection

variable {V : ∀ i, Set (σ i → k)} {a : ∀ i, σ i → k} (H : Projection D V a)

def point := readAll (D := D) H.coord

theorem compose (i) (z) (P : MvPolynomial (σ i) k) :
    eval z (aeval (H.coord i) P) = eval (H.point z i) P := by
  have h := comp_aeval_apply (H.coord i) (aeval z) P
  simp only [aeval_eq_eval] at h
  exact h

variable {b : I → ℕ} (T : ∀ i, Tests (V i) (a i) (Fin (b i)))

abbrev Index (D : Family k) (b : I → ℕ) := Fin D.count ⊕ (Σ i, Fin (b i))

def pull : Index D b → MvPolynomial (Fin D.vars) k :=
  Sum.elim D.equations fun j => aeval (H.coord j.1) ((T j.1).eqn j.2)

theorem initial (j) : eval D.origin (H.pull T j) = 0 := by
  rcases j with j|⟨i,j⟩
  · exact D.fixed j
  change eval _ (aeval _ _) = _
  rw [H.compose,point,H.origin]
  exact (T i).initial j

theorem finite [Finite I] :
    {z ∈ zeroLocus k D.ideal | ∀ j, eval z (H.pull T j) = 0}.Finite := by
  let W := {z ∈ zeroLocus k D.ideal | ∀ j, eval z (H.pull T j) = 0}
  have hsub : W ⊆ D.locus := fun _ hz => ⟨hz.1,fun j => hz.2 (.inl j)⟩
  have hi : (H.point '' W).Finite := by
    apply (Set.Finite.pi (fun i => (T i).finite)).subset
    rintro _ ⟨x,hx,rfl⟩ i _
    refine ⟨H.image _ (hsub hx) i,fun j => ?_⟩
    rw [← H.compose]
    exact hx.2 (.inr ⟨i,j⟩)
  exact Set.Finite.of_finite_fibers H.point hi fun y _ =>
    (H.fibres y).subset fun _ h => ⟨hsub h.1,h.2⟩

variable [IsAlgClosed k] [Fintype I]

include H T in
theorem height :
    D.dimension ≤ (D.count:ℕ∞) + ↑(∑ i, b i) := by
  have h := cut D.through (H.pull T) (H.initial T) (H.finite T)
  simpa only [Family.dimension,Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,
    Nat.cast_add] using h

include H in
theorem bound [∀ i, Fintype (σ i)] :
    D.dimension ≤ (D.count:ℕ∞) + ↑(∑ i, number (V i) (a i)) :=
  H.height (fun i => Classical.choice (minimal (V i) (a i)))

end Projection

end BoxMoments.Dimension
