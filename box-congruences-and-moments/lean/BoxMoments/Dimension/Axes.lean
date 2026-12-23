module

public import BoxMoments.Dimension.Coordinates
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Local dimension from a coordinate subspace

The coordinate axes here are free coordinates, with zero prescribed
elsewhere. Successively setting them to zero constructs a strict chain
of primes in the coordinate ring of any locus containing the subspace.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Dimension

open MvPolynomial Finset

variable {σ k : Type*} [Field k]

def axes (k : Type*) [Field k] (s : Finset σ) : Set (σ → k) :=
  {x | ∀ i ∉ s, x i = 0}

theorem axes_mono {s t : Finset σ} (h : s ⊆ t) : axes k s ⊆ axes k t :=
  fun _ hx i hi => hx i (fun h' => hi (h h'))

theorem axes_prime [Infinite k] (s : Finset σ) :
    (vanishingIdeal k (axes k s)).IsPrime := by
  classical
  let u : σ → MvPolynomial σ k := fun i => if i ∈ s then X i else 0
  let f := eval₂Hom C u
  have e (x : σ → k) (p : MvPolynomial σ k) :
      eval x (f p) = eval (fun i => if i ∈ s then x i else 0) p := by
    change eval x (eval₂ C u p) = _
    rw [eval_eval₂]
    have h : (eval x).comp C = RingHom.id k := by ext; simp
    have hu : (fun i => eval x (u i)) = (fun i => if i ∈ s then x i else 0) := by
      funext i
      by_cases h : i ∈ s <;> simp [u,h]
    rw [h,hu]
    rfl
  suffices vanishingIdeal k (axes k s) = RingHom.ker f by
    rw [this]
    exact RingHom.ker_isPrime _
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [e,map_zero]
    exact h _ (fun i hi => ite_eq_right hi)
  · intro h x hx
    have he : (fun i => if i ∈ s then x i else 0) = x := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi,show i ∉ s → x i = 0 from hx i]
    have hh := e x p
    rw [h,map_zero,he] at hh
    exact hh.symm

variable [Infinite k]

theorem axes_dimension {S : Set (σ → k)} (s : Finset σ) (hs : axes k s ⊆ S) :
    (s.card : ℕ∞) ≤ localDim S 0 := by
  classical
  let I := vanishingIdeal k S
  let f := Ideal.Quotient.mk I
  let A (t : Finset σ) := vanishingIdeal k (axes k (s \ t))
  let Q (t : Finset σ) := (A t).map f
  have le (t) : RingHom.ker f ≤ A t := by
    rw [show f = Ideal.Quotient.mk I from rfl, Ideal.mk_ker]
    exact vanishingIdeal_anti_mono ((axes_mono sdiff_subset).trans hs)
  have prime (t) : (Q t).IsPrime := by
    let : (A t).IsPrime := axes_prime _
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (le t)
  have back (t) : Ideal.comap f (Q t) = A t := by
    rw [show Q t = (A t).map f from rfl, Ideal.comap_map_of_surjective' f
      Ideal.Quotient.mk_surjective, sup_eq_left.mpr (le t)]
  have chain : ∀ t ⊆ s, (t.card : ℕ∞) ≤ (Q t).height := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      intro ht
      have h := insert_subset_iff.mp ht
      have he : Q t < Q (insert i t) := by
        apply lt_of_le_not_ge
        · exact Ideal.map_mono (vanishingIdeal_anti_mono (axes_mono
            (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))))
        intro h'
        have hle := Ideal.comap_mono (f := f) h'
        rw [back,back] at hle
        have hv : X i ∈ A (insert i t) := by
          rw [show A _ = vanishingIdeal k _ from rfl, mem_vanishingIdeal_iff]
          intro x hx
          rw [aeval_X]
          exact hx i (by simp)
        let x : σ → k := fun j => if j = i then 1 else 0
        have hx : x ∈ axes k (s \ t) := by
          intro j hj
          exact ite_eq_right (by rintro rfl; exact hj (mem_sdiff.mpr ⟨h.1,hi⟩))
        have hh := mem_vanishingIdeal_iff.mp (hle hv) x hx
        simp [x] at hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left (ih h.2) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime he)
  have he : axes k (s \ s) = {0} := by
    ext x
    simp [axes,_root_.funext_iff]
  have h := chain s (Subset.refl s)
  simp only [Q,A,he] at h
  exact h

end BoxMoments.Dimension
