module

public import BoxMoments.Surface.Horizontal
public import BoxMoments.Surface.Transform
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Principal relations from factorization

Over the affine coordinate ring, factor any nonzero equation into
primes. Both its horizontal multiplicities and its degrees in the
eleven charts add. Thus the boundary vector of every principal divisor
is recovered from its horizontal part.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Surface.Boundary

namespace Horizontal

def part {f : Affine} (hf : f ≠ 0) : Horizontal →₀ ℝ :=
  Finsupp.ofSupportFinite (fun P => (mult f P:ℝ))
    ((finite hf).subset (fun P h hP => h (by change (mult f P:ℝ) = 0; rw [hP,Nat.cast_zero])))

theorem part_apply {f : Affine} (hf : f ≠ 0) (P : Horizontal) : part hf P = (mult f P:ℝ) := by
  rw [part,Finsupp.ofSupportFinite_coe]

theorem part_mul {f g : Affine} (hf : f ≠ 0) (hg : g ≠ 0) :
    part (mul_ne_zero hf hg) = part hf + part hg := by
  ext P
  rw [add_apply,part_apply,part_apply,part_apply,mult,
    multiplicity_mul P.prime (FiniteMultiplicity.of_prime_left P.prime (mul_ne_zero hf hg)),
    Nat.cast_add]
  rfl

theorem part_unit {f : Affine} (hf : IsUnit f) : part hf.ne_zero = 0 := by
  ext P
  have hz : mult f P = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => P.prime.not_isUnit (isUnit_of_dvd_unit h hf))
  rw [part_apply,hz,Nat.cast_zero,zero_apply]

theorem part_generator (P : Horizontal) : part P.prime.ne_zero = Finsupp.single P 1 := by
  ext Q
  rw [part_apply]
  by_cases h : Q = P
  · subst Q
    rw [self,Nat.cast_one,Finsupp.single_eq_same]
  rw [other h,Nat.cast_zero,Finsupp.single_eq_of_ne h]

theorem generator {f : Affine} (hf : Prime f) :
    ∃ P : Horizontal, Associated f P.equation := by
  let P : Horizontal := ⟨Ideal.span {f},(Ideal.span_singleton_prime hf.ne_zero).mpr hf,
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf.ne_zero) hf.not_isUnit⟩
  exact ⟨P,Ideal.span_singleton_eq_span_singleton.mp P.span⟩

end Horizontal

theorem poles_mul {f g : Affine} (hf : f ≠ 0) (hg : g ≠ 0) :
    poles (lift (f*g)) = poles (lift f) + poles (lift g) := by
  funext A
  change ((toChart A (f*g)).natDegree:ℝ) =
    (toChart A f).natDegree + ((toChart A g).natDegree:ℝ)
  rw [map_mul,Polynomial.natDegree_mul ((map_ne_zero_iff _ (injective A)).mpr hf)
    ((map_ne_zero_iff _ (injective A)).mpr hg),Nat.cast_add]

theorem poles_unit {f : Affine} (h : IsUnit f) : poles (lift f) = 0 := by
  funext A
  change ((toChart A f).natDegree:ℝ) = 0
  rw [Polynomial.natDegree_eq_zero_of_isUnit (h.map (toChart A)),Nat.cast_zero]

def move := Finsupp.linearCombination ℝ (fun P : Horizontal => poles (lift P.equation))

theorem factor {f : Affine} (hf : f ≠ 0) : move (Horizontal.part hf) = poles (lift f) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x h => rw [Horizontal.part_unit h,map_zero,poles_unit h]
  | h₃ f p h hp ih =>
    rw [Horizontal.part_mul hp.ne_zero h,map_add,ih h,poles_mul hp.ne_zero h]
    obtain ⟨P,u,hu⟩ := Horizontal.generator hp
    have he : Horizontal.part hp.ne_zero = Horizontal.part P.prime.ne_zero := by
      ext Q
      rw [Horizontal.part_apply,Horizontal.part_apply,Horizontal.mult,Horizontal.mult,
        multiplicity_eq_of_associated_right (show Associated p P.equation from ⟨u,hu⟩)]
    rw [he,Horizontal.part_generator,move,Finsupp.linearCombination_single,one_smul,← hu,
      poles_mul hp.ne_zero u.ne_zero,poles_unit u.isUnit,add_zero]

end BoxMoments.Surface.Boundary
