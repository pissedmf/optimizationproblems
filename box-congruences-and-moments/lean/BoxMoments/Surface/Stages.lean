module

public import BoxMoments.Surface.Threshold

/-!
# Numerical divisor classes at a blowup stage

Use the standard pushforward and fibre intersection formulas for a
blowup of disjoint smooth centres. They are the geometric inputs.
The direct sum and the independence calculation are derived here.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

abbrev Centers (n : ℕ) := {A : Label // A.val.card = n}

theorem counts : Fintype.card (Centers 2) = 6 ∧ Fintype.card (Centers 1) = 4 ∧
    Fintype.card Label = 11 := by decide

variable {E F I : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [Fintype I] [DecidableEq I]

structure Stage (E F I : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [DecidableEq I] where
  pull : E →ₗ[ℝ] F
  push : F →ₗ[ℝ] E
  exceptional : I → F
  fibre : I → F →ₗ[ℝ] ℝ
  composite : ∀ x, push (pull x) = x
  contracted : ∀ i, push (exceptional i) = 0
  vertical : ∀ i x, fibre i (pull x) = 0
  normal : ∀ i j, fibre i (exceptional j) = if i = j then -1 else 0

namespace Stage

variable (S : Stage E F I)

def expand : E × (I → ℝ) →ₗ[ℝ] F where
  toFun a := S.pull a.1 + ∑ i, a.2 i • S.exceptional i
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_smul,sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,
      smul_add,Finset.smul_sum,smul_assoc]

theorem expand_eq (x : E) (v : I → ℝ) :
    S.expand (x,v) = S.pull x + ∑ i, v i • S.exceptional i := rfl

theorem push_expand (a : E × (I → ℝ)) : S.push (S.expand a) = a.1 := by
  rcases a with ⟨x,v⟩
  simp [expand_eq,S.composite,S.contracted]

theorem fibre_expand (a : E × (I → ℝ)) (i : I) :
    S.fibre i (S.expand a) = -a.2 i := by
  rcases a with ⟨x,v⟩
  simp [expand_eq,S.vertical,S.normal,smul_eq_mul]

theorem injective : Function.Injective S.expand := by
  intro a b h
  apply Prod.ext
  · rw [← S.push_expand a,← S.push_expand b,h]
  funext i
  exact neg_injective (by rw [← S.fibre_expand a i,← S.fibre_expand b i,h])

end Stage

end BoxMoments.Surface.Boundary
