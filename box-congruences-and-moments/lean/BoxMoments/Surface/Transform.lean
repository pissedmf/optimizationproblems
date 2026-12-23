module

public import BoxMoments.Surface.Stages

/-!
# Passing from pullback classes to strict transforms

The infinity plane contains all six points with multiplicity one.
Its strict transform contains each of the four lines with multiplicity
one. No line centre is contained in a point exceptional divisor.
Thus each exceptional coefficient in pullback coordinates is the
corresponding strict coefficient minus the plane coefficient.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

abbrev Coordinates := Label → ℝ

def difference (n : ℕ) : Coordinates →ₗ[ℝ] (Centers n → ℝ) where
  toFun v A := v A.val - v infinity
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

structure Tower (E F : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] where
  points : Stage ℝ E (Centers 2)
  lines : Stage E F (Centers 1)

namespace Tower

variable (B : Tower E F)

def first : Coordinates →ₗ[ℝ] E :=
  B.points.expand.comp ((LinearMap.proj infinity).prod (difference 2))

def strict : Coordinates →ₗ[ℝ] F :=
  B.lines.expand.comp (B.first.prod (difference 1))

theorem formula (v : Coordinates) :
    B.strict v =
      B.lines.pull (B.points.pull (v infinity) +
        ∑ P : Centers 2, (v P.val - v infinity) • B.points.exceptional P) +
        ∑ L : Centers 1, (v L.val - v infinity) • B.lines.exceptional L := rfl

theorem injective : Function.Injective B.strict := by
  intro v w he
  have hl : (B.first v,difference 1 v) = (B.first w,difference 1 w) :=
    B.lines.injective he
  have hp : (v infinity,difference 2 v) = (w infinity,difference 2 w) :=
    B.points.injective (congrArg Prod.fst hl)
  have hh : v infinity = w infinity := congrArg Prod.fst hp
  funext A
  have hc := A.property
  rcases (show A.val.card = 0 ∨ A.val.card = 1 ∨ A.val.card = 2 by omega) with h|h|h
  · rwa [show A = infinity from Subtype.ext (card_eq_zero.mp h)]
  · have hs : v A - v infinity = w A - w infinity :=
      congrFun (congrArg Prod.snd hl) (⟨A,h⟩ : Centers 1)
    exact sub_left_inj.mp (by rwa [hh] at hs)
  have hs : v A - v infinity = w A - w infinity :=
    congrFun (congrArg Prod.snd hp) (⟨A,h⟩ : Centers 2)
  exact sub_left_inj.mp (by rwa [hh] at hs)

def prime (A : Label) : F := B.strict (Pi.single A 1)

theorem decompose (v : Coordinates) :
    B.strict v = ∑ A, v A • B.prime A := by
  simp only [prime,← map_smul,← map_sum]
  apply congrArg B.strict
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

end Tower

end BoxMoments.Surface.Boundary
