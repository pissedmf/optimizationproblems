module

public import BoxMoments.Analysis.Cross

/-!
# Recombination on bounded-degree graphs

No factor for the total number of edges appears. The estimate depends
only on the two maximum degrees. A matching costs nothing.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β ι κ η : Type*} [DecidableEq ι] [DecidableEq κ]
  {d : ℕ} {E : Finset η} {a : η → ι} {b : η → κ}

def DegreeLE (E : Finset η) (a : η → ι) (d : ℕ) :=
  ∀ i, (fibre E a i).card ≤ d

theorem matching_degree (h : Set.InjOn a E) : DegreeLE E a 1 := by
  intro i
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  exact h hx hy (he.trans hf.symm)

theorem degree_mass (h : DegreeLE E a d) (s : Finset α) (f : α → ι) (w : α → ℂ) :
    ∑ e ∈ E, mass (fibre s f (a e)) w ≤ d * mass s w := by
  simp only [mass,fibre,sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hc : ((fibre E a (f x)).card : ℝ) ≤ d := Nat.cast_le.mpr (h _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (sq_nonneg (‖w x‖)))
  rw [← nsmul_eq_mul, ← sum_const, fibre, sum_filter]
  exact sum_congr rfl fun _ _ => by simp only [eq_comm]

theorem edge_norm (ha : DegreeLE E a d) (hb : DegreeLE E b d)
    (s : Finset α) (t : Finset β) (f : α → ι) (g : β → κ) (w : α → ℂ) (v : β → ℂ) :
    ∑ e ∈ E, twoNorm (fibre s f (a e)) w * twoNorm (fibre t g (b e)) v ≤
      d * (twoNorm s w * twoNorm t v) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  simp only [twoNorm_sq]
  refine (mul_le_mul (Real.sqrt_le_sqrt (degree_mass ha s f w))
    (Real.sqrt_le_sqrt (degree_mass hb t g v)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _),
    mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rfl

theorem fibre_product (s : Finset α) (t : Finset β) (f : α → ι) (g : β → κ) (i : ι) (j : κ) :
    fibre (s ×ˢ t) (Prod.map f g) (i,j) = fibre s f i ×ˢ fibre t g j := by
  ext ⟨x,y⟩
  simp only [fibre,mem_filter,mem_product,Prod.map_apply,Prod.mk.injEq]
  tauto

/-- Summing four class norms when the pair of labels on either side
determines the pair on the other side. This includes (10.4). -/
theorem rectangle {a : η → ι × ι} {b : η → κ × κ}
    (ha : Set.InjOn a E) (hb : Set.InjOn b E)
    (s : Finset α) (t : Finset β) (f : α → ι) (g : β → κ) (w : α → ℂ) (v : β → ℂ) :
    ∑ e ∈ E, (twoNorm (fibre s f (a e).1) w * twoNorm (fibre t g (b e).1) v) *
      (twoNorm (fibre s f (a e).2) w * twoNorm (fibre t g (b e).2) v) ≤
      mass s w * mass t v := by
  have h := edge_norm (matching_degree ha) (matching_degree hb) (s ×ˢ s) (t ×ˢ t)
    (Prod.map f f) (Prod.map g g) (pairWeight w w) (pairWeight v v)
  rw [Nat.cast_one, one_mul, pair_norm, pair_norm, ← sq, ← sq, twoNorm_sq, twoNorm_sq] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun e _ => ?_
  cases a e
  cases b e
  rw [fibre_product, fibre_product, pair_norm, pair_norm]
  ring

end BoxMoments
