module

public import BoxMoments.Curves.Inverse
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Transferring the parametrization to the sites

Two coordinates have the same relations when a polynomial vanishes on
the entire parametrized image exactly when it vanishes along a filter.
Clearing one denominator transfers the rational inverse to those sites.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Finset

namespace BoxMoments.Curves

section Clear

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

def clear (p : K[X]) (a b : A) :=
  ∑ i ∈ range (p.natDegree + 1),
    algebraMap K A (p.coeff i) * a^i * b^(p.natDegree-i)

theorem map_clear (φ : A →ₐ[K] B) (p : K[X]) {a b : A} {z : B} (h : φ a = z * φ b) :
    φ (clear p a b) = aeval z p * φ b ^ p.natDegree := by
  rw [clear,_root_.map_sum,aeval_eq_sum_range,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [_root_.map_mul, AlgHom.commutes, _root_.map_pow,h,mul_pow,Algebra.smul_def]
  rw [← mul_assoc, mul_assoc _ (φ b ^ i), ← pow_add, he]

theorem self_aeval (z : K) (p : K[X]) : aeval z p = p.eval z := by
  rw [aeval_def]
  exact eval₂_at_apply (RingHom.id K) z

end Clear

variable {K ι : Type*} [Field K] {u v : K[X]} {x y : ι → K} {W : Ultrafilter ι}

def Same (W : Ultrafilter ι) (x y : ι → K) (u v : K[X]) : Prop :=
  ∀ P : K[X][X], aevalAeval u v P = 0 ↔ ∀ᶠ i in W, P.evalEval (x i) (y i) = 0

theorem Same.regular (hs : Same W x y u v) {P : K[X][X]} (h : aevalAeval u v P ≠ 0) :
    ∀ᶠ i in W, P.evalEval (x i) (y i) ≠ 0 := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro he
  apply h
  exact (hs P).mpr (he.mono fun i hi => not_not.mp hi)

theorem Same.recovers (hs : Same W x y u v) {p r : K[X]} {a b c : K[X][X]}
    (hb : aevalAeval u v b ≠ 0) (ha : aevalAeval u v a = r * aevalAeval u v b)
    (he : p.comp r = aevalAeval u v c) :
    ∀ᶠ i in W, p.eval (a.evalEval (x i) (y i) / b.evalEval (x i) (y i)) =
      c.evalEval (x i) (y i) := by
  have hm : aevalAeval u v (clear p a b - c*b^p.natDegree) = 0 := by
    rw [_root_.map_sub,map_clear _ p ha,← comp_eq_aeval,he,_root_.map_mul,
      _root_.map_pow,sub_self]
  filter_upwards [hs.regular hb,(hs _).mp hm] with i hi hx
  let φ := aevalAeval (R := K) (x i) (y i)
  have hh : φ b ≠ 0 := by simpa only [φ,coe_aevalAeval_eq_evalEval] using hi
  have hf : φ a = φ a / φ b * φ b := (div_mul_cancel₀ _ hh).symm
  have ht : φ (clear p a b - c*b^p.natDegree) = 0 := by
    simpa only [φ,coe_aevalAeval_eq_evalEval] using hx
  rw [_root_.map_sub,map_clear _ p hf,self_aeval,_root_.map_mul,_root_.map_pow,
    sub_eq_zero] at ht
  simpa only [φ,coe_aevalAeval_eq_evalEval] using mul_right_cancel₀ (pow_ne_zero _ hh) ht

theorem Resolution.recover (R : Resolution u v) (hs : Same W x y u v) :
    ∀ᶠ i in W, R.den.evalEval (x i) (y i) ≠ 0 ∧
      let t := R.num.evalEval (x i) (y i) / R.den.evalEval (x i) (y i)
      R.p.eval t = x i ∧ R.q.eval t = y i := by
  have hl := hs.recovers (c := C X) R.regular R.inverse
    (R.first.trans (aevalAeval_X _ _).symm)
  have hr := hs.recovers (c := X) R.regular R.inverse
    (R.second.trans (aevalAeval_Y _ _).symm)
  filter_upwards [hs.regular R.regular,hl,hr] with i hi he hf
  exact ⟨hi,by simpa only [evalEval_C,eval_X] using he,by simpa using hf⟩

end BoxMoments.Curves
