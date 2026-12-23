module

public import BoxMoments.Jets.Closed
public import BoxMoments.Jets.Detection

/-!
# Identity interpolation, Lemma 2.5

The finite cut, the bound on the number of tests and the local
dimension bound follow from the same table of simultaneous jets.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets.CurveData

open Poles Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [Fintype ι]
  (D : CurveData k F α ι) {K : ℕ}

theorem cost (hk : 0 < K) (h : D.free K) (hm : D.width < D.m * (K+1)) :
    number D.locus D.a ≤ Fintype.card ι * D.m := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    ((D.system h).tests hk (D.small hm)).bound

theorem of_detects (hk : 0 < K) (h : D.free K) (hd : detects D.rows K) (ha : D.a ∈ D.locus) :
    localDim D.locus D.a ≤ (Fintype.card ι:ℕ∞) * D.m := by
  let T := (D.system h).tests hk hd
  have ht : D.a ∈ Dimension.closure D.locus := zeroLocus_vanishingIdeal_le _ ha
  have hf : {x ∈ Dimension.closure D.locus | ∀ j, eval x (T.eqn j) = 0}.Finite :=
    T.finite.subset fun _ hx => ⟨D.closed hx.1,hx.2⟩
  simpa only [localDim,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
    Dimension.cut ht T.eqn T.initial hf

theorem at_point (hk : 0 < K) (h : D.free K) (hm : D.width < D.m * (K+1)) (ha : D.a ∈ D.locus) :
    localDim D.locus D.a ≤ (Fintype.card ι:ℕ∞) * D.m :=
  D.of_detects hk h (D.small hm) ha

theorem identities (hk : 0 < K) (h : D.free K) (hm : D.m = D.total / K + 1)
    (ha : D.a ∈ D.locus) :
    localDim D.locus D.a ≤ (Fintype.card ι:ℕ∞) * ((D.total / K + 1 : ℕ) : ℕ∞) :=
  (D.at_point hk h (D.enough hk hm) ha).trans (by rw [hm])

end BoxMoments.Jets.CurveData
