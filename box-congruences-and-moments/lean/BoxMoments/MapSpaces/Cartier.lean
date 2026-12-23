module

public import BoxMoments.MapSpaces.Affine

/-!
# Conditions from a pulled-back effective Cartier divisor

For every point of the distinguished pullback use a local equation
of the divisor on the target. Only the indicated finite Taylor
coefficients of this equation have to be regular in the Hom chart.
Their vanishing forces equality of the entire pulled-back divisor by
constancy of degree.
-/

@[expose] public section

noncomputable section

open PowerSeries

namespace BoxMoments.MapSpaces

open Poles Curve

variable {k F α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {T : Uniformizers C} {A : Affine k}
    {D : α →₀ ℕ} {E : A.Point → α →₀ ℕ}

structure LocalEquation (T : Uniformizers C) (E : A.Point → α →₀ ℕ)
    (p : α) (m : ℕ) where
  f : A.Point → localRing (C.place p)
  nz : ∀ z, (f z).val ≠ 0
  ord : ∀ z, (C.place p).ord (f z).val = E z p
  regular : ∀ i : Fin m, A.Regular fun z => coeff i.val (Taylor.expand (T p) (f z))

namespace LocalEquation

variable {p : α} {m : ℕ} (G : LocalEquation T E p m)

def fn (i : Fin m) (z : A.Point) := coeff i.val (Taylor.expand (T p) (G.f z))

theorem detects (z : A.Point) : (∀ i, G.fn i z = 0) ↔ m ≤ E z p := by
  rw [show (∀ i, G.fn i z = 0) ↔ (C.place p).atLeast m (G.f z).val from ?_]
  · rw [Place.atLeast_iff,or_iff_right (G.nz z),G.ord,Int.ofNat_le]
  rw [Taylor.criterion (T p)]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.isLt⟩

end LocalEquation

structure Cartier (T : Uniformizers C) (D : α →₀ ℕ) (E : A.Point → α →₀ ℕ) where
  initial : E A.origin = D
  cost : ∀ z, degree (E z) = degree D
  eqn : ∀ i, LocalEquation T E (marks D i) (D (marks D i))

namespace Cartier

variable (G : Cartier T D E) {n : ℕ}

def index (h : degree D = n) : Coeffs D ≃ Fin n :=
  Fintype.equivFinOfCardEq ((count D).trans h)

def equations (h : degree D = n) : A.Equations n where
  fn j := let a := (index h).symm j
          (G.eqn a.1).fn a.2
  reg j := (G.eqn _).regular _
  through j := by
    generalize (index h).symm j = a
    exact ((G.eqn a.1).detects A.origin).mpr (by rw [G.initial]) a.2

theorem same (h : degree D = n) (z : A.Point) (hz : (G.equations h).Holds z) :
    E z = D := by
  symm
  apply fixed _ (G.cost z).symm
  intro p
  by_cases hp : p ∈ D.support
  · let i := D.support.equivFin ⟨p,hp⟩
    have hi : marks D i = p := congrArg Subtype.val
      (D.support.equivFin.symm_apply_apply ⟨p,hp⟩)
    rw [← hi]
    apply ((G.eqn i).detects z).mp
    intro l
    have hu (a : Coeffs D) : (G.eqn a.1).fn a.2 z = 0 := by
      obtain ⟨j,rfl⟩ := (index h).symm.surjective a
      exact hz j
    exact hu ⟨i,l⟩
  rw [Finsupp.notMem_support_iff.mp hp]
  exact Nat.zero_le _

end Cartier

end BoxMoments.MapSpaces
