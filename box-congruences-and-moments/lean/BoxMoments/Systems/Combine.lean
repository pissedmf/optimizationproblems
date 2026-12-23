module

public import BoxMoments.Systems.Basis
public import BoxMoments.Polynomial.Paths

/-!
# Combining local systems by multiplying by complementary factors

For a prime p dividing q, multiply each row by q divided by the full
p-part. This factor is invertible modulo p, and converts the equation
at an integral solution to a global congruence modulo q.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Systems

variable {ι : Type*} [Fintype ι] {p q K : ℕ} {Λ : Finset (ι → ℕ)}
variable {F : Path.Systems ι q} {x : ι → ℤ}

def monomials {R : Type*} [CommRing R] (Λ : Finset (ι → ℕ)) (z : ι → R) (e : Λ) :=
  ∏ i, z i ^ e.val i

def complement (q p : ℕ) := q / p ^ q.factorization p

def multiple (Λ : Finset (ι → ℕ)) (p : ℕ) (f : Coeff ι (ZMod q)) (e : Λ) : ℤ :=
  complement q p * ((f e.val).val : ℤ)

def allRows (Λ : Finset (ι → ℕ)) (F : Path.Systems ι q) : Set (Λ → ℤ) :=
  {w | ∃ p ∈ q.primeFactors, ∃ f ∈ F p, w = multiple Λ p f}

theorem apply_row [NeZero q] {R : Type*} [CommRing R] (φ : ZMod q →+* R)
    (z : ι → R) (p : ℕ) (f : Coeff ι (ZMod q)) :
    linear (monomials Λ z) (multiple Λ p f) =
      (complement q p : R) * Grid.value Λ f φ z := by
  have he (e : ι → ℕ) : ((f e).val : R) = φ (f e) := by
    rw [← map_natCast φ,ZMod.natCast_zmod_val]
  rw [Grid.value,← sum_coe_sort Λ,mul_sum]
  simp only [linear,LinearMap.coe_mk,AddHom.coe_mk,monomials,multiple,Int.cast_mul,
    Int.cast_natCast,he,mul_assoc]

theorem complement_kills (p q : ℕ) (z : ZMod q)
    (h : ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z = 0) :
    (complement q p : ZMod q) * z = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm : q = complement q p * p^q.factorization p :=
    (Nat.ordProj_mul_ordCompl_eq_self q p).symm.trans (mul_comm _ _)
  conv_lhs => rw [hm, Nat.cast_mul]
  exact mul_dvd_mul (dvd_refl _) h

theorem solved [NeZero q] (h : Path.Solves Λ F x) :
    ∀ w ∈ allRows Λ F, linear (monomials Λ (fun i => (x i : ZMod q))) w = 0 := by
  rintro _ ⟨p,hp,f,hf,rfl⟩
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [apply_row (RingHom.id (ZMod q))]
  apply complement_kills
  simpa only [Grid.value,RingHom.id_apply,map_sum,map_mul,map_prod,map_pow,map_intCast] using
    h p hpr hd f hf

theorem rigid [NeZero q] (h : Path.Good Λ F K x)
    [Fact p.Prime] (hp : p ∣ q) (u : ι → Polynomial (AlgebraicClosure (ZMod p)))
    (hu : ∀ j, (u j).natDegree ≤ K)
    (hx : ∀ j, (u j).eval 0 = (x j : AlgebraicClosure (ZMod p)))
    (he : ∀ w ∈ allRows Λ F, linear (monomials Λ u) w = 0) :
    ∀ j, (u j).natDegree = 0 := by
  refine h.2 p hp u hu hx fun f hf => ?_
  have hpr : p.Prime := Fact.out
  have hc := he _ ⟨p,Nat.mem_primeFactors.mpr ⟨hpr,hp,NeZero.ne q⟩,f,hf,rfl⟩
  rw [apply_row (C.comp (Path.reduce hp))] at hc
  refine (mul_eq_zero.mp hc).resolve_left ?_
  have hn := hpr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hpr (NeZero.ne q))
  intro hz
  have hh := congrArg (fun P : Polynomial (AlgebraicClosure (ZMod p)) => P.eval 0) hz
  simp only [eval_natCast,eval_zero,CharP.cast_eq_zero_iff _ p] at hh
  exact hn hh

end BoxMoments.Systems
