module

public import BoxMoments.FourCubes.Target

/-!
# Each of the four readings loses its assigned prime
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.FourCubes

open Triples Adelic

namespace Pattern

variable (P : Pattern)

theorem factors : P.Q.primeFactors = univ.image P.p := by
  have h : ∀ p ∈ univ.image P.p, Nat.Prime p := by
    intro p hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact P.prime r
  rw [Q,show P.M = fun r => P.p r ^ 3 from rfl,Finset.prod_pow,
    Nat.primeFactors_pow _ (by decide)]
  conv_rhs => rw [← Nat.primeFactors_prod h,prod_image P.inj.injOn]

theorem bad_only (r : Reading) :
    bad (levels P.coeff (P.p r)) (columns P.coeff pair (P.p r)) 0 ⊆ {r} := by
  let s : Index → Finset ℤ := fun _ => {1}
  have hs : Uniform P.coeff s := by
    intro i x hx y hy
    rw [show x = 1 from mem_singleton.mp hx,show y = 1 from mem_singleton.mp hy]
  have hu : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod P.Q) := by
    intro x hx i
    rw [show x i = 1 from mem_singleton.mp (mem_box.mp hx i),Int.cast_one]
    exact isUnit_one
  have hx : site ∈ box s := mem_box.mpr (fun _ => mem_singleton_self _)
  have he : pair ∈ equalPairs (box s) (part P.coeff univ) :=
    mem_equalPairs.mpr ⟨⟨hx,hx⟩,rfl⟩
  have hp : P.p r ∈ P.Q.primeFactors := P.factors.symm ▸ mem_image_of_mem _ (mem_univ r)
  have hh := separated hp hs hu he
  rw [extra,ite_eq_right (show P.p r ≠ 2 by have := P.big r; omega)] at hh
  apply bad_single hh
  · exact mem_bad.mpr (show 0 < deficit _ (columns P.coeff pair (P.p r) r) by
      rw [P.deficit_one]; decide)
  have hl : levels P.coeff (P.p r) = fun _ => 3 := by
    funext i
    unfold levels exponent
    rw [P.order,P.factor]
  rw [hl]
  decide

theorem exact_price (r : Reading) :
    price P.Q.primeFactors (levels P.coeff) (columns P.coeff pair) r = P.p r := by
  have hp : P.p r ∈ P.Q.primeFactors := P.factors.symm ▸ mem_image_of_mem _ (mem_univ r)
  rw [price,prod_eq_single_of_mem _ hp,P.deficit_one,pow_one]
  intro p hq hn
  rw [P.factors] at hq
  obtain ⟨s,_,rfl⟩ := mem_image.mp hq
  have hu : r ∉ bad (levels P.coeff (P.p s)) (columns P.coeff pair (P.p s)) 0 :=
    fun h => hn (congrArg P.p (mem_singleton.mp (P.bad_only s h)).symm)
  rw [mem_bad,not_lt,Nat.le_zero] at hu
  rw [hu,pow_zero]

theorem amount_eq (r : Reading) :
    P.p r * amount P.coeff univ (addOrderOf (Triples.read P.coeff pair r)) = P.Q := by
  rw [← P.exact_price r,spent]
  exact Nat.dvd_antisymm (modulus_dvd _ _) (by
    conv_lhs => rw [← P.order 0]
    exact dvd_lcm (mem_univ _))

end Pattern

end BoxMoments.FourCubes
