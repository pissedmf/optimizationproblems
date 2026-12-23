module

public import BoxMoments.Poles.Subspace
public import BoxMoments.Poles.Formula

/-!
# Homogenization in a basis of each pole space

The equations have coefficients in the function field F. The scalar
coordinates in a basis, and their projective denominators, are over k.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Poles

variable {ι k F : Type*} [Field k] [Field F] [Algebra k F] {n : ι → ℕ}

abbrev BasisData (n : ι → ℕ) (F : Type*) := ∀ i, Fin (n i) → F

def value (b : BasisData n F) (x : Vector n k) (i : ι) : F :=
  ∑ j, algebraMap k F (x i j) * b i j

theorem value_smul (b : BasisData n F) (x : Vector n k) (s : ι → k) (i : ι) :
    value b (fun a j => s a * x a j) i = algebraMap k F (s i) * value b x i := by
  simp only [value,map_mul,mul_sum,mul_assoc]

def expression (b : BasisData n F) (i : ι) : MvPolynomial (Slots n) F :=
  ∑ j, X ⟨i,some j⟩ * C (b i j)

theorem expression_eval (b : BasisData n F) (y : Slots n → k) (i : ι) :
    atPoint y (expression b i) = value b (num y) i := by
  simp only [atPoint,expression,value,num,map_sum,map_mul,eval_X,Function.comp_apply,eval_C]

variable [DecidableEq ι] [Fintype ι] (b : BasisData n F) (d : ι → ℕ) (c : Coeff ι F) (J : Finset ι)

def form : MvPolynomial (Slots n) F :=
  equation d (C ∘ c) J (expression b) (fun i => X ⟨i,none⟩)

theorem form_eq (y : Slots n → k) :
    atPoint y (form b d c J) =
      equation d c J (value b (num y)) (algebraMap k F ∘ den y) := by
  rw [form,map_equation]
  have hc : atPoint y ∘ (C ∘ c) = c := by funext e; simp [atPoint]
  have hb : atPoint y ∘ expression b = value b (num y) :=
    funext fun i => expression_eval b y i
  have hd : atPoint y ∘ (fun i => (X ⟨i,none⟩ : MvPolynomial (Slots n) F)) =
      algebraMap k F ∘ den y := by funext i; simp [atPoint,den]
  rw [hc,hb,hd]

theorem form_scaled (x : Vector n k) (s : ι → k) :
    atPoint (scaled x s) (form b d c J) =
      (∏ i ∈ Jᶜ, s i ^ d i) • Grid.top d c J (value b x) := by
  rw [form_eq,extract d c J ∅ (value b (num (scaled x s)))
    (algebraMap k F ∘ den (scaled x s)) (value b x) (disjoint_empty_right _) (by simp)
    (fun i _ => value_smul b x s i),prod_empty,one_mul,union_empty,Algebra.smul_def,map_prod]
  simp only [Function.comp_apply,den,scaled,map_pow]

variable {S : Set (Vector n k)} {y : Slots n → k}

theorem Limit.contact (h : Limit S y) (L : Submodule k F)
    (hc : ∀ x ∈ S, Grid.top d c J (value b x) ∈ L) :
    atPoint y (form b d c J) ∈ L := by
  apply h.subspace
  intro x hx s
  rw [form_scaled]
  exact L.smul_mem _ (hc x hx)

end BoxMoments.Poles
