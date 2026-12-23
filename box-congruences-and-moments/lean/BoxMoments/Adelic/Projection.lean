module

public import BoxMoments.Adelic.Local

/-!
# Projection to exact prime powers

The order at the p-component is precisely the p-part of the original
additive order. This includes the zero coefficient, whose order is one.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {q p : ℕ} {ι : Type*}

def component (q p : ℕ) : ZMod q →+* ZMod (p^q.factorization p) :=
  ZMod.castHom (Nat.ordProj_dvd q p) _

theorem component_unit {x : ℤ} (p : ℕ) (hu : IsUnit (x : ZMod q)) :
    IsUnit (x : ZMod (p^q.factorization p)) := by
  simpa only [map_intCast] using hu.map (component q p)

theorem component_order [NeZero q] (hp : p.Prime) (c : ZMod q) :
    addOrderOf (component q p c) = p ^ exponent p c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Nat.dvd_antisymm
  · have hd : addOrderOf (component q p c) ∣ addOrderOf c :=
      addOrderOf_map_dvd (component q p).toAddMonoidHom c
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (conductor_dvd (component q p c))
    rw [hk] at hd ⊢
    exact (hp.pow_dvd_iff_dvd_ordProj (addOrderOf_pos c).ne').mp hd
  let m := addOrderOf (component q p c)
  let d := q / p ^ q.factorization p
  have hm : p ^ q.factorization p ∣ m * c.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← nsmul_eq_mul, ← ZMod.cast_eq_val]
    exact addOrderOf_nsmul_eq_zero (component q p c)
  have hmd : addOrderOf c ∣ m * d := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ← ZMod.natCast_zmod_val c,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_right_comm]
    have hx := mul_dvd_mul hm (dvd_refl d)
    rw [show p^q.factorization p * d = q from Nat.ordProj_mul_ordCompl_eq_self q p] at hx
    exact hx
  exact ((Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left _).dvd_of_dvd_mul_right
    ((Nat.ordProj_dvd (addOrderOf c) p).trans hmd)

def localCoeff (c : ι → ZMod q) (p : ℕ) (i : ι) := component q p (c i)

def levels (c : ι → ZMod q) (p : ℕ) (i : ι) := exponent p (c i)

theorem project_part (c : ι → ZMod q) (p : ℕ) (J : Finset ι) (x : ι → ℤ)
    (hu : ∀ i, IsUnit (x i : ZMod q)) :
    part (localCoeff c p) J x = component q p (part c J x) := by
  rw [part, part, map_sum]
  exact sum_congr rfl fun i _ => (reduce_reciprocal (Nat.ordProj_dvd q p) (c i) (hu i)).symm

theorem local_order [NeZero q] (c : ι → ZMod q) (p : ℕ) (hp : p ∈ q.primeFactors) :
    ∀ i, addOrderOf (localCoeff c p i) = p^(levels c p i) :=
  fun i => component_order (Nat.prime_of_mem_primeFactors hp) (c i)

theorem levels_le [NeZero q] (c : ι → ZMod q) (p : ℕ) (i : ι) :
    levels c p i ≤ q.factorization p :=
  Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (addOrderOf_pos (c i)).ne'
    (NeZero.ne q)).mpr (conductor_dvd (c i))) p

/-- Reassemble exponents as a positive integer on each list. -/
def assemble (q : ℕ) (g : ℕ → ι → ℕ) (i : ι) := ∏ p ∈ q.primeFactors, p^(g p i)

theorem assemble_pos (q : ℕ) (g : ℕ → ι → ℕ) (i : ι) : 0 < assemble q g i :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem assemble_levels [NeZero q] (c : ι → ZMod q) :
    assemble q (levels c) = fun i => addOrderOf (c i) := by
  funext i
  have h := addOrderOf_pos (c i)
  have ht := Nat.prod_primeFactors_pow_factorization h.ne'
  refine Eq.trans ?_ ht.symm
  symm
  apply prod_subset (Nat.primeFactors_mono (conductor_dvd _) (NeZero.ne q))
  intro p hp hn
  have hd : ¬p ∣ addOrderOf (c i) :=
    fun hd => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, h.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]

end BoxMoments.Adelic
