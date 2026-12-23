module

public import BoxMoments.Expansion.Witness

/-!
# A finite contact test implies the order estimates after translation

Poles in the moving terms are charged against the support function,
so the entire unscaled equation costs at most one. The contact
condition recovers the extra m steps after clearing denominators.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Expansion

open Scaling Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {L : Type} [Field L] {D : Scale L} {a m : ℕ} {ρ : ℝ} {u : ι → ℝ}
  {c : Entries Λ → L[X]} {x p : ι → L[X]}

theorem polynomial_order {r : ℝ} {q : L[X]} (h : ∀ n, D.high (q.coeff n) r) :
    D.series.high (Polynomial.coeToPowerSeries.ringHom q) r := by
  intro n
  rw [show Polynomial.coeToPowerSeries.ringHom q = (q : PowerSeries L) from rfl,coeff_coe]
  exact h n

structure Contact (D : Scale L) (a m : ℕ) (u : ι → ℝ)
    (c : Entries Λ → L[X]) (x p : ι → L[X]) : Prop where
  pos : ∀ i, 0 ≤ u i
  le : ∀ i, u i ≤ 1
  budget : ∀ e : Λ, Cluster.weight e.val u ≤ 1
  regular : ∀ l n, D.high ((c l).coeff n) 0
  base : ∀ i n, D.high ((x i).coeff n) 0
  move : ∀ i n, D.high ((p i).coeff n) (-u i)
  vanishes : ∀ j n, n < m+a*(Cluster.degree Λ+1) → (row (X^a) c j (x+p)).coeff n = 0

theorem Contact.cost (H : Contact D a m u c x p) (j : Λ) (n : ℕ) :
    D.high ((row (X^a) c j (x+p)).coeff n) (-1) := by
  let f : L[X] →+* PowerSeries L := Polynomial.coeToPowerSeries.ringHom
  have hx : D.series.high (f (X^a)) 0 := by
    refine polynomial_order fun l => ?_
    rw [coeff_X_pow]
    split
    · exact D.one
    exact D.zero _
  have hb : D.series.high (f (row (X^a) c j (x+p))) (-1) := by
    rw [map_row]
    refine row_high hx (fun l => polynomial_order (H.regular l)) ?_ H.budget j
    intro i
    rw [Function.comp_apply,Pi.add_apply,map_add]
    exact D.series.add (D.series.lower (polynomial_order (H.base i)) (neg_nonpos.mpr (H.pos i)))
      (polynomial_order (H.move i))
  rw [← coeff_coe]
  exact hb n

theorem Contact.expansion (H : Contact D a m u c x p) (hr : 0 < ρ) (hm : 0 < m)
    {w : PowerSeries L} {z t : L} (ht : D.Exact t (Cluster.step ρ m)) (hz : D.high z 0)
    (hw : D.series.high w 0) (he : shift z X * w = 1) :
    Cluster.Expansion D.toGauge (interpret w z t a ∘ c) (interpret w z t a ∘ x)
      (interpret w z t a ∘ p) (Cluster.step ρ m * a) (ρ/4) := by
  have hs := positive_step hr hm
  have aux (q : L[X]) (hq : ∀ n, D.high (q.coeff n) 0) :
      D.series.high (interpret w z t a q) (-(Cluster.step ρ m * a)) := by
    exact D.series.lower (interpret_high (s := 0) hw hz ht hs.le hq (by simp))
      (by push_cast; linarith)
  refine ⟨by positivity,fun l => aux _ (H.regular l),fun i => aux _ (H.base i),?_⟩
  intro j
  have hadd : (interpret w z t a ∘ x) + (interpret w z t a ∘ p) =
      interpret w z t a ∘ (x+p) := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply,interpret_add]
  rw [hadd,← interpret_row he ht.nz]
  refine D.series.lower (interpret_high hw hz ht hs.le (H.cost j) (H.vanishes j)) ?_
  rw [Nat.cast_add,add_sub_cancel_right,step_mul hm]
  linarith

end BoxMoments.Expansion
