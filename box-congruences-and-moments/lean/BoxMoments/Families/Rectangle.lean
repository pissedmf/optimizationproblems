module

public import BoxMoments.Witness.Integral
public import BoxMoments.Polynomial.Grid

/-!
# Passing a finite relative system to the universal path test

Choose one rectangular support containing every monomial and enough
rows for the equations. Zero rows do not change the solution functor.
The coefficient ring can itself be a polynomial ring in parameters.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Systems

variable {ι J A R : Type*} [Fintype ι] [CommRing A] [CommRing R]

structure Rectangle (Q : J → MvPolynomial ι A) where
  Λ : Finset (ι → ℕ)
  c : Entries Λ → A
  row : Λ → MvPolynomial ι A
  representation : ∀ j, Grid.poly Λ (fun e =>
    if h : e ∈ Λ then c (j,⟨e,h⟩) else 0) = row j
  original : ∀ i, ∃ j, row j = Q i
  padding : ∀ j, row j = 0 ∨ ∃ i, row j = Q i

variable (Q : J → MvPolynomial ι A)

def pack [Fintype J] [Nonempty ι] : Rectangle Q := by
  classical
  let D := Fintype.card J + univ.sup (fun j => (Q j).totalDegree)
  let Λ := Grid.rect (fun _ : ι => D)
  let s (i : J) : Λ := ⟨fun _ => (Fintype.equivFin J i).val,
    Grid.mem_rect.mpr fun _ => (Fintype.equivFin J i).isLt.le.trans (Nat.le_add_right _ _)⟩
  have hs : Function.Injective s := by
    intro i j he
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact (Fintype.equivFin J).injective (Fin.ext (congrFun (congrArg Subtype.val he) k))
  let row (j : Λ) := if h : ∃ i, s i = j then Q h.choose else 0
  let c (j : Entries Λ) := (row j.1).coeff (Finsupp.equivFunOnFinite.symm j.2.val)
  have hr (j : Λ) : row j = 0 ∨ ∃ i, row j = Q i := by
    unfold row
    split
    · rename_i h
      exact Or.inr ⟨h.choose,rfl⟩
    exact Or.inl rfl
  refine ⟨Λ,c,row,fun j => ?_,fun i => ?_,hr⟩
  · have hd (k) : (row j).degreeOf k ≤ D := by
      rcases hr j with h|⟨i,h⟩
      · simp [h]
      rw [h]
      exact (degreeOf_le_totalDegree (Q i) k).trans
        ((le_sup (f := fun j => (Q j).totalDegree) (mem_univ i)).trans (Nat.le_add_left _ _))
    refine Eq.trans ?_ (Grid.poly_coeff _ _ hd)
    apply sum_congr rfl
    intro e he
    simp only [dite_eq_left he,c]
  refine ⟨s i,?_⟩
  have h : ∃ l, s l = s i := ⟨i,rfl⟩
  simp only [row,dite_eq_left h,hs h.choose_spec]

namespace Rectangle

variable {Q} (D : Rectangle Q)

theorem reads (φ : A →+* R) (x : ι → R) (j : D.Λ) :
    eval₂Hom φ x (D.row j) = ∑ e : D.Λ, φ (D.c (j,e)) * monomials D.Λ x e := by
  rw [← D.representation,Grid.eval_poly,Grid.value,← sum_attach]
  apply sum_congr rfl
  intro e _
  rw [dite_eq_left e.property]
  rfl

theorem common (φ : A →+* R) (x : ι → R) :
    (∀ j, (∑ e : D.Λ, φ (D.c (j,e)) * monomials D.Λ x e) = 0) ↔
      ∀ i, eval₂Hom φ x (Q i) = 0 := by
  simp only [← D.reads]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := D.original i
    rw [← hj,h]
  intro h j
  rcases D.padding j with hh|⟨i,hh⟩
  · rw [hh,map_zero]
  rw [hh,h]

end Rectangle

end BoxMoments.Families
