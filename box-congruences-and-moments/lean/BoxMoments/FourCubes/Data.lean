module

public import BoxMoments.Conflicts.Digits
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Four prime cubes and three unit coefficients

Assign one distinct prime to each of the four readings. At that
prime preselect signs so that the three signed phases at the
diagonal site are 1, 1 and p-2.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.FourCubes

open Triples Adelic RationalData

structure Pattern where
  p : Reading → ℕ
  prime : ∀ r, (p r).Prime
  big : ∀ r, 3 < p r
  inj : Function.Injective p

namespace Pattern

variable (P : Pattern)

def M (r : Reading) := P.p r ^ 3
abbrev Q := ∏ r, P.M r

theorem pos (r : Reading) : 0 < P.M r := pow_pos (P.prime r).pos _

instance : NeZero P.Q := ⟨(prod_pos (fun r _ => P.pos r)).ne'⟩

theorem factor (r : Reading) : P.Q.factorization (P.p r) = 3 := by
  rw [Q,Nat.factorization_prod_apply (fun x _ => (P.pos x).ne'),sum_eq_single_of_mem r
    (mem_univ _)]
  · exact Nat.factorization_pow_self (P.prime r)
  intro s _ hn
  rw [M,(P.prime s).factorization_pow,Finsupp.single_eq_of_ne (fun h => hn (P.inj h.symm))]

theorem coprime : Pairwise (Function.onFun Nat.Coprime P.M) :=
  fun i j h => ((((Nat.coprime_primes (P.prime i) (P.prime j)).mpr
    (fun he => h (P.inj he))).pow_left _).pow_right _)

def raw (r : Reading) (i : Index) : ZMod (P.M r) :=
  if i = 2 then (P.p r:ZMod (P.M r)) - 2 else 1

def localValue (r : Reading) (i : Index) :=
  signed (sign r) (P.raw r) i

def coeff (i : Index) : ZMod P.Q :=
  (ZMod.prodEquivPi P.M P.coprime).symm (fun r => P.localValue r i)

theorem component (r : Reading) (i : Index) :
    (ZMod.prodEquivPi P.M P.coprime) (P.coeff i) r = P.localValue r i := by
  rw [coeff,RingEquiv.apply_symm_apply]

theorem raw_unit (r : Reading) (i : Index) : IsUnit (P.raw r i) := by
  unfold raw
  split
  · have h := P.big r
    rw [← Nat.cast_ofNat (R := ZMod (P.M r)) (n := 2),← Nat.cast_sub (show 2 ≤ P.p r by omega),
      ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,(P.prime r).coprime_iff_not_dvd]
    exact fun h' => (show P.p r - 2 < P.p r by omega).not_ge (Nat.le_of_dvd (by omega) h')
  exact isUnit_one

theorem unit (i : Index) : IsUnit (P.coeff i) := by
  let f := ZMod.prodEquivPi P.M P.coprime
  have h (r : Reading) : IsUnit (f (P.coeff i) r) := by
    rw [show f (P.coeff i) r = _ from P.component r i,localValue,signed]
    split
    · exact (P.raw_unit r i).neg
    exact P.raw_unit r i
  let y := f.symm (fun r => (f (P.coeff i) r)⁻¹)
  have hy : P.coeff i * y = 1 := by
    apply f.injective
    rw [map_mul,map_one]
    unfold y
    rw [RingEquiv.apply_symm_apply]
    exact funext fun r => ZMod.mul_inv_of_unit _ (h r)
  exact isUnit_of_mul_isUnit_left (hy ▸ isUnit_one)

theorem order (i : Index) : addOrderOf (P.coeff i) = P.Q := by
  obtain ⟨a,ha⟩ := ZMod.natCast_zmod_surjective (P.coeff i)
  have hu := P.unit i
  rw [← ha,ZMod.isUnit_iff_coprime] at hu
  rw [← ha,ZMod.addOrderOf_coe a (NeZero.ne _),hu.symm.gcd_eq_one,Nat.div_one]

end Pattern

end BoxMoments.FourCubes
