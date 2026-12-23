module

public import BoxMoments.Surface.Parameters
public import Mathlib.Tactic.Ring

/-!
# The sharp interpolation rate for polynomial curves

The projections of independently general points to either coordinate
pair are algebraically independent. We only need these two projections.
A separate argument using the hyperplane equation covers a single mark.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Surface

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]

def affine (x y : L) := C (y-x) * X + C x

theorem affine_degree (x y : L) : (affine x y).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X.le)
    (by simp)

theorem pair (P Q : L[X]) (t : ι → L)
    (hx : AlgebraicIndependent K (Sum.elim (fun i => P.eval (t i)) (fun i => Q.eval (t i))))
    (ha : 1 < Fintype.card ι) : Fintype.card ι ≤ P.natDegree + Q.natDegree := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp ha
  have ht : t j ≠ t i := by
    intro he
    have hh : Sum.inl j = (Sum.inl i : ι ⊕ ι) := hx.injective (by simp [he])
    exact hij (Sum.inl.inj hh).symm
  let B := affine (t i) (t j)
  let v (k : ι) := (t k - t i)/(t j - t i)
  have hB : ∀ k, B.eval (v k) = t k := by
    intro k
    simp only [B,v,affine,eval_add,eval_mul,eval_C,eval_X]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht),sub_add_cancel]
  have h (R : L[X]) : (R.comp B).natDegree ≤ R.natDegree :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (affine_degree _ _)).trans_eq (mul_one _))
  apply le_trans _ (Nat.add_le_add (h P) (h Q))
  apply normalized (K := K) _ _ v _ i j hij (by simp [v]) (by simp [v,sub_ne_zero.mpr ht])
  simpa only [eval_comp,hB]

/-- The hyperplane alone forces two nonconstant coordinates on a moving curve. -/
theorem two_degrees {ι : Type} [Fintype ι] (P : ι → L[X]) (hp : ∑ i, P i = 0)
    (hm : ∃ i, 0 < (P i).natDegree) : 2 ≤ ∑ i, (P i).natDegree := by
  classical
  obtain ⟨i,hi⟩ := hm
  rw [← add_sum_erase _ _ (mem_univ i)] at hp ⊢
  have hx : (P i).natDegree ≤ ∑ j ∈ univ.erase i, (P j).natDegree := by
    conv_lhs => rw [eq_neg_of_add_eq_zero_left hp,natDegree_neg]
    exact natDegree_sum_le_of_forall_le _ _ fun _ hj => single_le_sum
      (f := fun j => (P j).natDegree) (fun _ _ => Nat.zero_le _) hj
  omega

def General (K : Type) [Field K] [Algebra K L] (x : ι → Fin 4 → L) :=
  AlgebraicIndependent K (Sum.elim (fun i => x i 0) (fun i => x i 1)) ∧
  AlgebraicIndependent K (Sum.elim (fun i => x i 2) (fun i => x i 3))

/-- No nonconstant polynomial curve interpolates more than half its
total degree in independently general marked points. -/
theorem curve (P : Fin 4 → L[X]) (t : ι → L) (hp : ∑ i, P i = 0)
    (hm : ∃ i, 0 < (P i).natDegree) (hx : General K (fun k i => (P i).eval (t k))) :
    2 * Fintype.card ι ≤ ∑ i, (P i).natDegree := by
  rcases le_or_gt (Fintype.card ι) 1 with ha|ha
  · exact le_trans (by omega : 2 * Fintype.card ι ≤ 2) (two_degrees P hp hm)
  have h := pair (P 0) (P 1) t hx.1 ha
  have g := pair (P 2) (P 3) t hx.2 ha
  rw [Fin.sum_univ_four]
  omega

theorem line (x : Fin 2 → Fin 4 → L) (hx : General K x) (hs : ∀ k, ∑ i, x k i = 0) :
    ∃ P : Fin 4 → L[X], (∑ i, P i) = 0 ∧ (∀ i, (P i).eval 0 = x 0 i) ∧
      (∀ i, (P i).eval 1 = x 1 i) ∧ (∑ i, (P i).natDegree) = 4 := by
  let P (i) := affine (x 0 i) (x 1 i)
  have h0 (i) : (P i).eval 0 = x 0 i := by simp [P,affine]
  have h1 (i) : (P i).eval 1 = x 1 i := by simp [P,affine]
  have hsum : ∑ i, P i = 0 := by
    simp only [P,affine,sum_add_distrib,← sum_mul,← map_sum,sum_sub_distrib,hs]
    simp
  refine ⟨P,hsum,h0,h1,le_antisymm ?_ ?_⟩
  · exact (sum_le_sum (s := univ) (fun i _ => affine_degree (x 0 i) (x 1 i))).trans (by simp)
  let t : Fin 2 → L := ![0,1]
  have he : (fun k i => (P i).eval (t k)) = x := by
    funext k i
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with rfl|rfl
    · exact h0 i
    · exact h1 i
  have hm : 0 < (P 0).natDegree := by
    by_contra! hn
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    have hv : x 0 0 = x 1 0 := by rw [← h0,← h1,hc,eval_C,eval_C]
    have h : Sum.inl 0 = (Sum.inl 1 : Fin 2 ⊕ Fin 2) := hx.1.injective hv
    exact absurd h (by decide)
  simpa using curve (K := K) P t hsum ⟨0,hm⟩ (by rwa [he])

end BoxMoments.Surface
