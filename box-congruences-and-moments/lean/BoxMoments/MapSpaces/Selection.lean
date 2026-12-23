module

public import BoxMoments.MapSpaces.Original

/-!
# Choosing all sample points before shrinking the Hom chart

The projective line coordinates of the base are fixed using twice
their degrees plus one. On the constrained family one more point
than the pole bound suffices for each site coordinate.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces

open Poles Curve Deformations

variable {Z ι : Type*} {r e : ℕ} {S : Source}

structure Selection (U : Original S Z ι r) (e : ℕ) where
  base : ∀ i, Fin (2 * (e * degree (U.B i)) + 1) ↪ S.α
  regular : ∀ i j, U.B i (base i j) = 0
  site : ∀ j i, Fin (degree (e • U.H j i) + 1) ↪ S.α
  avoids : ∀ j i l, (e • U.H j i) (site j i l) = 0

def select (U : Original S Z ι r) (e : ℕ) : Selection U e := by
  letI := U.infinite
  choose b hb using fun i => sample (U.B i).support (2 * (e * degree (U.B i)) + 1)
  choose x hx using fun j i => sample (e • U.H j i).support (degree (e • U.H j i) + 1)
  exact ⟨b,fun i l => Finsupp.notMem_support_iff.mp (hb i l),x,
    fun j i l => Finsupp.notMem_support_iff.mp (hx j i l)⟩

variable {U : Original S Z ι r} (P : Selection U e)

theorem Selection.base_regular (he : 0 < e) (i l) :
    (U.C.place (P.base i l)).atLeast 0 (U.z i ^ e) :=
  MapSpaces.regular U.C (e • U.B i) (by rw [smul_apply,P.regular,smul_zero]) (U.powers (U.base i) he)

theorem Selection.site_regular (he : 0 < e) (j i l) :
    (U.C.place (P.site j i l)).atLeast 0 (U.x j i ^ e) :=
  MapSpaces.regular U.C _ (P.avoids j i l) (U.powers (U.bounded j i) he)

end BoxMoments.MapSpaces
