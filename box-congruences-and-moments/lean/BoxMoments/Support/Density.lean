module

public import BoxMoments.Support.Collision

/-!
# Avoiding finitely many exceptional sites

On a positive-dimensional prime support, a polynomial that misses the
ideal still misses it after multiplying by linear forms excluding any
fixed finite list of points.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι A K : Type*} [Field K] {S : Scale} {E T V : GroupOf A}
variable {t β : ℝ} {R : Reading E ι K}

/-- The K-rational points satisfying all the common equations. -/
def Locus (R : Reading E ι K) (T : GroupOf A) : Set (ι → K) :=
  {y | ∀ f ∈ R.relations T, eval y f = 0}

theorem in_locus {x : ℕ → A} (hx : On x T) : R.value x ∈ Locus R T :=
  fun _ hf => hf x hx

variable [Nonempty A]

theorem Stable.vary (ht : Stable S R T t β) (hb : 0 ≤ β) :
    ∃ j, ∀ c : K, X j - C c ∉ R.relations T := by
  obtain ⟨x,y,hx,hy,hn⟩ := ht.many.two (add_nonneg ht.nonneg hb)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (R.separates x y (hx.mono ht.subset)
    (hy.mono ht.subset) hn)
  refine ⟨j,fun c h => hj ?_⟩
  have hf : R.value x j - c = 0 := by simpa using h x hx
  have hg : R.value y j - c = 0 := by simpa using h y hy
  exact (sub_eq_zero.mp hf).trans (sub_eq_zero.mp hg).symm

/-- Replace an arbitrary point of the support by an actual sequence
of sites in the chosen residue class. -/
theorem Stable.dense (ht : Stable S R T t β) (hb : 0 ≤ β)
    (he : R.relations V = R.relations T) (f : MvPolynomial ι K)
    {y : ι → K} (hy : y ∈ Locus R T) (hf : eval y f ≠ 0) (B : Finset (ι → K)) :
    ∃ x, On x V ∧ eval (R.value x) f ≠ 0 ∧ R.value x ∉ B := by
  classical
  obtain ⟨j,hj⟩ := ht.vary hb
  let g := ∏ b ∈ B, (X j - C (b j) : MvPolynomial ι K)
  have hp := ht.prime
  have hg : g ∉ R.relations T := by
    intro h
    obtain ⟨b,_,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hj (b j) hh
  have hn : f*g ∉ R.relations V := by
    rw [he]
    intro h
    exact hf (hy f ((hp.mem_or_mem h).resolve_right hg))
  change ¬∀ x, On x V → eval (R.value x) (f*g) = 0 at hn
  push Not at hn
  obtain ⟨x,hx,ha⟩ := hn
  rw [map_mul,mul_ne_zero_iff] at ha
  refine ⟨x,hx,ha.1,fun hm => ha.2 ?_⟩
  unfold g
  rw [map_prod]
  exact prod_eq_zero hm (by simp)

end BoxMoments.Support
