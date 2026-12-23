module

public import BoxMoments.Rees.Units
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Three independent ideal filtrations

A Laurent monomial of degree (i,j,k) is charged to the positive
parts of the degrees. Coefficients may have denominators that are
positive integers times powers of one designated ring element.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Rees

abbrev Index := ℤ × ℤ × ℤ

def first : Index := (1,0,0)
def second : Index := (0,1,0)
def third : Index := (0,0,1)
def weight (w : ℕ) : Index := (1,1,w)

structure Filtration (R : Type*) [CommRing R] where
  I : Ideal R
  J : Ideal R
  L : Ideal R
  a : R

namespace Filtration

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (B : Filtration R)

def level (d : Index) := B.I^d.1.toNat * B.J^d.2.1.toNat * B.L^d.2.2.toNat

theorem level_mul (i j : Index) : B.level i * B.level j ≤ B.level (i+j) := by
  simp only [level,Prod.fst_add,Prod.snd_add]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (B.I ^ _),← pow_add,← pow_add,← pow_add]
  exact Ideal.mul_mono (Ideal.mul_mono (Ideal.pow_le_pow_right (by omega))
    (Ideal.pow_le_pow_right (by omega))) (Ideal.pow_le_pow_right (by omega))

theorem level_weight (w n : ℕ) : B.level (n • weight w) = (B.I*B.J*B.L^w)^n := by
  simp [weight,level,mul_pow,← pow_mul]
  rw [← Nat.cast_mul,Int.toNat_natCast,Nat.mul_comm]

theorem level_neg (d : Index) (h : 0 ≤ d) : B.level (-d) = ⊤ := by
  obtain ⟨h₁,h₂,h₃⟩ : 0 ≤ d.1 ∧ 0 ≤ d.2.1 ∧ 0 ≤ d.2.2 := h
  simp [level,Int.toNat_eq_zero.mpr (neg_nonpos.mpr h₁),
    Int.toNat_eq_zero.mpr (neg_nonpos.mpr h₂),Int.toNat_eq_zero.mpr (neg_nonpos.mpr h₃)]

theorem level_zero : B.level 0 = ⊤ := by simpa using B.level_neg 0 le_rfl

def den (n e : ℕ) : R := n * B.a^e

theorem den_mul (n e m f : ℕ) : B.den n e * B.den m f = B.den (n*m) (e+f) := by
  rw [den,den,den,Nat.cast_mul,pow_add,mul_mul_mul_comm]

def Allowed (d : Index) (y : K) :=
  ∃ (n e : ℕ), 0 < n ∧ ∃ x ∈ B.level d, algebraMap R K (B.den n e) * y = algebraMap R K x

variable {B} {i j : Index} {y z : K}

theorem Allowed.embedded {x : R} (hx : x ∈ B.level i) :
    B.Allowed i (algebraMap R K x) :=
  ⟨1,0,Nat.one_pos,x,hx,by simp [den]⟩

theorem Allowed.zero (B : Filtration R) (i : Index) : B.Allowed i (0:K) :=
  ⟨1,0,Nat.one_pos,0,Ideal.zero_mem _,by simp⟩

theorem Allowed.add (hy : B.Allowed i y) (hz : B.Allowed i z) : B.Allowed i (y+z) := by
  obtain ⟨n,e,hn,x,hx,h⟩ := hy
  obtain ⟨m,f,hm,t,ht,g⟩ := hz
  refine ⟨n*m,e+f,Nat.mul_pos hn hm,_,(B.level i).add_mem
    ((B.level i).mul_mem_left (B.den m f) hx) ((B.level i).mul_mem_left (B.den n e) ht),?_⟩
  rw [← den_mul,map_mul,map_add,map_mul,map_mul,← h,← g]
  ring

theorem Allowed.mul (hy : B.Allowed i y) (hz : B.Allowed j z) : B.Allowed (i+j) (y*z) := by
  obtain ⟨n,e,hn,x,hx,h⟩ := hy
  obtain ⟨m,f,hm,t,ht,g⟩ := hz
  refine ⟨n*m,e+f,Nat.mul_pos hn hm,_,B.level_mul i j (Ideal.mul_mem_mul hx ht),?_⟩
  rw [← den_mul,map_mul,map_mul,mul_mul_mul_comm,h,g]

theorem Allowed.rational [CharZero K] [Algebra ℚ K] (B : Filtration R) (r : ℚ) :
    B.Allowed 0 (algebraMap ℚ K r) := by
  refine ⟨r.den,0,r.den_pos,r.num,by rw [level_zero]; trivial,?_⟩
  have he : algebraMap ℚ K r = (r:K) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) r
  rw [den,pow_zero,mul_one,map_natCast,map_intCast,he,mul_comm]
  rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]

end Filtration

end BoxMoments.Rees
