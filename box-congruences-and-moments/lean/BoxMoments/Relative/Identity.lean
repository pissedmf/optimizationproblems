module

public import BoxMoments.Relative.Coordinates
public import BoxMoments.LocalHeights.Models

/-!
# Realizing the single comparison class for exact equations

The coefficient of the sum of the coordinate poles is rational. There
is no coefficient grid or evaluation divisor. The curve argument uses
the open constructed in Families.Patch.exact_open.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Relative.Identity

open Geometry Asymptotic LocalHeights Sections PathGeometry

variable {ι : Type*} [Fintype ι] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r K : ℕ} {G : Relative.Chart D r (empty ι)}
    {pairs : FixedPair → Prop} (R : Resolution pairs G) (C : Coordinates R.B)

def list (K : ℕ) : System R.B (Option Empty) where
  cls _ := C.initial R.F + ((Fintype.card ι : ℝ) / K) • ∑ j, ∑ i, R.B.classes (C.H j i)
  metric _ z := R.F.before z + (2:ℝ) • poles (base z) +
    ((Fintype.card ι : ℝ) / K) • ∑ j, poles (z.x j)
  good _ := (C.initial_good R.F).add (C.all.scale _ ⟨(Fintype.card ι:ℚ) / K,by simp⟩)

theorem charts (hr : 3 ≤ r) {O : G.Y.datum.Point → Prop} (hO : ∀ᶠ y in G.Y.datum.generic, O y) :
    Nonempty (Identities V K R.inverse ((list R C K).model R.allowed) O) := by
  obtain ⟨A⟩ := G.lifts hO
  refine ⟨R.lift (list R C K) A hr,?_⟩
  exact same (fun z => (list R C K).agrees none (G.specialize A z))

def model (hr : 3 ≤ r)
    (h : Deformations.ExactReductions ι K r (list R C K).classes.numerical) :
    LocalHeights.IdentityModel (FixedPair.dataOf pairs) V D.E.P K r where
  H := (list R C K).model R.allowed
  R := R.inverse
  reductions := h
  charts _ := charts R C hr

end BoxMoments.Relative.Identity
