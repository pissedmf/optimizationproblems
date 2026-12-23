module

public import BoxMoments.Dimension.Coordinates
public import BoxMoments.Poles.Schedule

/-!
# Counting the linear equations in a slice

There is one condition per block and per round of evaluations. Even
zero-dimensional blocks and repeated tests need no special case.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Dimension

open Poles

variable {ι k : Type*} [Field k] {n : ι → ℕ}

def linear (a w : Vector n k) (i : ι) : MvPolynomial (Variables n) k :=
  (∑ j, X ⟨i,j⟩ * C (w i j)) - C (pairing (a i) (w i))

theorem linear_eq (a w : Vector n k) (i : ι) (x : Variables n → k) :
    eval x (linear a w i) = 0 ↔ pairing (unpack x i) (w i) = pairing (a i) (w i) := by
  simp only [linear,pairing,unpack,map_sub,map_sum,map_mul,eval_X,eval_C,sub_eq_zero]

variable [Fintype ι] [IsAlgClosed k]

theorem slice_bound {a : Vector n k} {w : ℕ → Vector n k} {m : ℕ}
    {V : Set (Vector n k)} (ha : a ∈ V)
    (hc : ∀ x ∈ closure (pack '' V), unpack x ∈ V)
    (hs : (slice a w m V).Finite) :
    localDim (pack '' V) (pack a) ≤ (m:ℕ∞) * Fintype.card ι := by
  let g (j : Fin m × ι) := linear a (w j.1.val) j.2
  have hz : pack a ∈ closure (pack '' V) :=
    zeroLocus_vanishingIdeal_le _ (Set.mem_image_of_mem pack ha)
  have hg (j) : eval (pack a) (g j) = 0 := (linear_eq ..).mpr rfl
  have hf : {z ∈ closure (pack '' V) | ∀ j, eval z (g j) = 0}.Finite := by
    apply (hs.image pack).subset
    rintro x ⟨hx,he⟩
    refine ⟨unpack x,⟨hc _ hx,fun t ht i => ?_⟩,rfl⟩
    exact (linear_eq ..).mp (he (⟨t,ht⟩,i))
  simpa only [localDim,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using cut hz g hg hf

end BoxMoments.Dimension
