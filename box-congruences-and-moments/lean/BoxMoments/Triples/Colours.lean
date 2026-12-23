module

public import BoxMoments.Triples.Avoid

/-!
# Separating opposite phases at every nonzero level

For each prime compare the two opposite representatives after reducing
the order to p at odd primes and to four at two.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

def extra (p : ℕ) := if p = 2 then 1 else 0

variable {p q : ℕ} [NeZero q]

theorem opposite_small {x y : ZMod q} (h : Pairing.side x = Pairing.side y) (he : x+y = 0) :
    addOrderOf x ≤ 2 := by
  have hneg : x = -y := eq_neg_of_add_eq_zero_left he
  have hy : y = -x := by rw [hneg,neg_neg]
  rw [hy] at h
  have hxx : x = -x := by
    apply ZMod.val_injective
    simp only [Pairing.side,neg_neg,decide_eq_decide] at h
    omega
  apply Nat.le_of_dvd (by decide)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,two_smul,← eq_neg_iff_add_eq_zero]
  exact hxx

def paint (p b : ℕ) (z : ZMod q) :=
  Pairing.side (p^(b-(extra p+1)) • component q p z)

theorem extra_large (hp : p.Prime) : 2 < p^(extra p + 1) := by
  have := hp.two_le
  by_cases h : p = 2
  · subst p; decide
  · rw [extra,ite_eq_right h,zero_add,pow_one]
    omega

theorem paint_bound (hp : p.Prime) {b : ℕ} {z v : ZMod q}
    (hz : exponent p z = b) (he : paint p b z = paint p b v) :
    b ≤ exponent p (z+v) + extra p := by
  by_contra! h
  have : NeZero p := ⟨hp.ne_zero⟩
  let k := b-(extra p+1)
  have hk : exponent p (z+v) ≤ k := by unfold k; omega
  have hzero : p^k • component q p z + p^k • component q p v = 0 := by
    rw [← smul_add,← map_add,← addOrderOf_dvd_iff_nsmul_eq_zero,component_order hp]
    exact pow_dvd_pow p hk
  have hsmall := opposite_small he hzero
  have horder := component_order hp z
  rw [hz] at horder
  change addOrderOf (p^k • component q p z) ≤ 2 at hsmall
  rw [scaled_order hp _ horder k,show b-k = extra p + 1 by unfold k; omega] at hsmall
  exact (extra_large hp).not_ge hsmall

def colours (c : Index → ZMod q) (i : Index) (x : ℤ) (p : ↥q.primeFactors) : Bool :=
  paint p.val (levels c p.val i) (reciprocal (c i) x)

def Uniform (c : Index → ZMod q) (s : Index → Finset ℤ) : Prop :=
  ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, colours c i x = colours c i y

omit [NeZero q] in
theorem uniform_piece (c : Index → ZMod q) (s : Index → Finset ℤ)
    (v : Index → ↥q.primeFactors → Bool) : Uniform c (piece s (colours c) v) :=
  fun _ _ hx _ hy => (mem_piece.mp hx).2.trans (mem_piece.mp hy).2.symm

theorem copy_bound {c : Index → ZMod q} {x y : Point} {s : Index → Finset ℤ}
    (h : Uniform c s) (hp : p ∈ q.primeFactors)
    (hu : ∀ i, IsUnit (x i : ZMod q)) (hx : x ∈ box s) (hy : y ∈ box s) (i : Index) :
    levels c p i ≤ exponent p (reciprocal (c i) (x i) + reciprocal (c i) (y i)) + extra p := by
  apply paint_bound (Nat.prime_of_mem_primeFactors hp)
  · rw [exponent,reciprocal_order _ (hu i)]
    rfl
  · exact congrFun (h i _ (mem_box.mp hx i) _ (mem_box.mp hy i)) ⟨p,hp⟩

end BoxMoments.Triples
