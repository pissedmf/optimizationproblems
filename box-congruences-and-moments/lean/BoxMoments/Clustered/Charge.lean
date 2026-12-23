module

public import BoxMoments.Clustered.Leading

/-!
# The degree budget for a moving coordinate
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Clustered

open Scaling Poles Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {u : ι → ℝ}

theorem charge [IsAlgClosed k] (T : ∀ p, Table S p) (hf : D.Constants f)
    (i : ι) {b : ℝ} (hl : ∀ j, D.high (y ⟨i,j⟩) (-b))
    (ht : ∃ j, D.Exact (y ⟨i,j⟩) (-b)) :
    ∃ d : Fin S.s → ℕ, ∑ p, d p ≤ S.data.h i ∧
      ∀ p, ∃ n ≤ S.A p + d p, D.Exact (((T p).read f y i).coeff n) (-b) := by
  classical
  obtain ⟨x,hx,he⟩ := leading (y := fun j => y ⟨i,j⟩) hf hl ht
  let z := Function.update (0 : Vector S.n k) i x
  have hz : z i = x := by simp [z]
  have hn : value S.b z i ≠ 0 := fun h => hx (hz.symm.trans (S.independent z i h))
  let d p := S.curve.charge (S.poles i) (value S.b z i) (S.q p)
  have hd : ∑ p, d p ≤ S.data.h i := Curve.contacts (S.bounded z i) hn S.q
  refine ⟨d,hd,fun p => ?_⟩
  have hh : S.A p+d p < (T p).H := by
    have h₁ : d p ≤ ∑ j, d j := single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ p)
    exact lt_of_le_of_lt (Nat.add_le_add_left (h₁.trans hd) _) ((T p).sections i)
  have hb := (T p).approximation (pack z) i
  obtain ⟨n,hne,hne'⟩ := Place.Parameter.seen hb hn (S.curve.charge_ge _ _ _) hh
  refine ⟨n,hne,he ((T p).b i) n ?_⟩
  rw [← hz]
  exact hne'

end BoxMoments.Clustered
