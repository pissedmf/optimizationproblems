module

public import BoxMoments.Relative.Cost

/-!
# Orders of principalized ideals at a valuation

Orders of generators may equal infinity. A single nonzero generator
suffices to define an integral minimum. The same calculation applies
at the generic point of a prime divisor and on a test curve.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative

open Poles

variable {k F J σ : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

theorem least_exists (s : Finset J) (a : J → F) (h : ∃ j ∈ s, a j ≠ 0) :
    ∃ m : ℤ, (∀ j ∈ s, ↑m ≤ P.v (a j)) ∧ ∃ j ∈ s, a j ≠ 0 ∧ P.ord (a j) = m := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hj'⟩ := exists_min_image s (fun j => P.v (a j)) ⟨i,hi⟩
  have hn : a j ≠ 0 := P.v.ne_top_iff.mp (ne_of_lt
    ((hj' i hi).trans_lt (lt_top_iff_ne_top.mpr (P.v.ne_top_iff.mpr he))))
  exact ⟨_,fun k hk => by rw [P.coe hn]; exact hj' _ hk,j,hj,hn,rfl⟩

def least {s : Finset J} {a : J → F} (h : ∃ j ∈ s, a j ≠ 0) : ℤ :=
  (least_exists P s a h).choose

theorem least_le {s : Finset J} {a : J → F} (h : ∃ j ∈ s, a j ≠ 0)
    (j : J) (hj : j ∈ s) : ↑(least P h) ≤ P.v (a j) :=
  (least_exists P s a h).choose_spec.1 j hj

theorem attained {s : Finset J} {a : J → F} (h : ∃ j ∈ s, a j ≠ 0) :
    ∃ j ∈ s, a j ≠ 0 ∧ P.ord (a j) = least P h := (least_exists P s a h).choose_spec.2

def degree (s : Finset (MvPolynomial σ ℤ)) := s.sup totalDegree

theorem cleared {s : Finset (MvPolynomial σ ℤ)} {x : σ → F}
    (h : ∃ f ∈ s, eval₂Hom (Int.castRingHom F) x f ≠ 0)
    {t : ℤ} (ht : 0 ≤ t) (hx : ∀ i, ↑(-t) ≤ P.v (x i)) :
    0 ≤ least P h + (degree s:ℤ) * t := by
  obtain ⟨f,hf,hn,he⟩ := attained P h
  have hh := polynomial_order P x f ht hx (b := degree s) (le_sup (f := totalDegree) hf)
  rw [← P.coe hn,he,WithTop.coe_le_coe] at hh
  omega

end BoxMoments.Relative
