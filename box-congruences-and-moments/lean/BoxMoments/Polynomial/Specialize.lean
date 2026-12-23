module

public import BoxMoments.Polynomial.Grid

/-!
# Specialization outside a chosen set of variables

Together with partial extraction, this is the algebraic step used when
short sides are frozen. It also applies to the auxiliary lower-dimensional
polynomial tests.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α R : Type*} [DecidableEq ι]

/-- Keep the coordinates in A, with no ordering choice. -/
def keep (A : Finset ι) (x : ι → α) (i : A) := x i.val

/-- Regard a subset of A as a subset of the original index set. -/
def expand (A : Finset ι) (J : Finset A) : Finset ι := J.image Subtype.val

@[simp] theorem mem_expand (A : Finset ι) (J : Finset A) (i : A) :
    i.val ∈ expand A J ↔ i ∈ J := by
  simp [expand]

theorem expand_sub (A : Finset ι) (J : Finset A) : expand A J ⊆ A := by
  exact image_subset_iff.mpr fun i _ => i.property

theorem expand_nonempty (A : Finset ι) {J : Finset A} (h : J.Nonempty) :
    (expand A J).Nonempty := h.image _

variable [Fintype ι] [CommSemiring R]

namespace Grid

/-- Set the frozen variables to u and collect like terms. -/
def specialize (d : ι → ℕ) (c : Coeff ι R) (A : Finset ι) (u : ι → R) : Coeff A R :=
  fun e => ∑ v ∈ fibre (rect d) (keep A) e, c v * ∏ i ∈ Aᶜ, u i ^ v i

theorem factor_split (d : ι → ℕ) (A : Finset ι) (J : Finset A)
    (x u : ι → R) (hu : ∀ i ∉ A, x i = u i) (e : ι → ℕ) :
    (∏ i, factor d (expand A J) x i (e i)) =
      (∏ i ∈ Aᶜ, u i ^ e i) * ∏ i : A, factor (keep A d) J (keep A x) i (keep A e i) := by
  rw [← prod_compl_mul_prod A, prod_subtype A (p := fun i => i ∈ A) (fun _ => Iff.rfl)]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have h : i ∉ A := mem_compl.mp hi
    have hh : i ∉ expand A J := fun he => h (expand_sub A J he)
    simp only [factor, ite_eq_right hh, hu i h]
  · refine prod_congr rfl fun i _ => ?_
    simp only [factor, mem_expand, keep]
    rfl

theorem top_specialize (d : ι → ℕ) (c : Coeff ι R) (A : Finset ι)
    (u x : ι → R) (hu : ∀ i ∉ A, x i = u i) (J : Finset A) :
    top (keep A d) (specialize d c A u) J (keep A x) =
      top d c (expand A J) x := by
  have hh : ∀ e ∈ rect d, keep A e ∈ rect (keep A d) :=
    fun e he => mem_rect.mpr fun i => mem_rect.mp he i.val
  unfold top
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun e _ => ?_
  rw [specialize, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [factor_split d A J x u hu v, ← mul_assoc, (mem_filter.mp hv).2]

end Grid

end BoxMoments
