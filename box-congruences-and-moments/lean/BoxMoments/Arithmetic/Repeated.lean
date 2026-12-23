module

public import BoxMoments.Arithmetic.Bands
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A single repeated list at arbitrary modulus

At each prime keep the multiplier and sign for the first power larger
than the repeat count. The label of a unit is the vector of these
local records. Any nonempty sum of at most k members of a common piece
has gcd dividing k!, including sums with repetitions.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Repeated

open BoxMoments.Orientation

variable {k p q : ℕ} {ι : Type*} [NeZero q]

/-- Precision used at a prime p. -/
def depth (p k : ℕ) := p ^ (Nat.log p k + 1)

abbrev Mark (k : ℕ) := Fin (k+1) × Bool
abbrev Label (q k : ℕ) := q.primeFactors → Mark k

/-- A single local record always exists on units. -/
theorem exists_mark (hk : 0 < k) (hq : k < q) (z : ZMod q) :
    ∃ b : Mark k, IsUnit z → Small k (read b.2 (b.1.val • z)) := by
  by_cases hz : IsUnit z
  · have hl : k ^ Fintype.card (Fin 1) < addOrderOf z := by simpa [conductor_unit hz] using hq
    obtain ⟨t, _, h⟩ := simultaneous hk (fun _ : Fin 1 => z)
    obtain ⟨σ, hσ⟩ := h 0 hl
    have he : k ^ Fintype.card (Fin 1) = k := by simp
    exact ⟨(⟨t.val, by have := t.isLt; omega⟩, σ), fun _ => small_of_mark hσ⟩
  · exact ⟨(0, false), fun h => (hz h).elim⟩

/-- We discard a prime power shorter than the required precision. -/
def localMark (hk : 0 < k) (hp : p.Prime) (z : ZMod q) : Mark k :=
  if hd : depth p k ∣ q then
    let ht : k < depth p k := Nat.lt_pow_succ_log_self hp.one_lt _
    letI : NeZero (depth p k) := ⟨(hk.trans ht).ne'⟩
    (exists_mark hk ht (ZMod.castHom hd (ZMod (depth p k)) z)).choose
  else (0, false)

omit [NeZero q] in
theorem localMark_spec (hk : 0 < k) (hp : p.Prime) (hd : depth p k ∣ q)
    (z : ZMod q) (hz : IsUnit z) :
    Small k (read (localMark hk hp z).2
      ((localMark hk hp z).1.val • ZMod.castHom hd (ZMod (depth p k)) z)) := by
  have ht : k < depth p k := Nat.lt_pow_succ_log_self hp.one_lt _
  have : NeZero (depth p k) := ⟨(hk.trans ht).ne'⟩
  unfold localMark
  rw [dite_eq_left hd]
  exact (exists_mark hk ht _).choose_spec (hz.map _)

def label (hk : 0 < k) (z : ZMod q) : Label q k :=
  fun p => localMark hk (Nat.prime_of_mem_primeFactors p.property) z

omit [NeZero q] in
theorem local_nonzero (hk : 0 < k) (hp : p.Prime) (hd : depth p k ∣ q)
    (J : Finset ι) (hJ : J.Nonempty) (hn : J.card ≤ k) (z : ι → ZMod q)
    (hz : ∀ i ∈ J, IsUnit (z i)) (b : Mark k) (hb : ∀ i ∈ J, localMark hk hp (z i) = b) :
    ZMod.castHom hd (ZMod (depth p k)) (∑ i ∈ J, z i) ≠ 0 := by
  have ht : k < depth p k := Nat.lt_pow_succ_log_self hp.one_lt _
  have : NeZero (depth p k) := ⟨(hk.trans ht).ne'⟩
  let f := ZMod.castHom hd (ZMod (depth p k))
  have h (i : ι) (hi : i ∈ J) : Small k (read b.2 (b.1.val • f (z i))) := by
    have hh := localMark_spec hk hp hd (z i) (hz i hi)
    rw [hb i hi] at hh
    exact hh
  have hnz := small_sum J hJ hn (fun i => read b.2 (b.1.val • f (z i))) h
  intro he
  change f (∑ i ∈ J, z i) = 0 at he
  rw [map_sum] at he
  apply hnz
  unfold BoxMoments.Orientation.read
  cases b.2 <;> simp [← mul_sum, he]

theorem gcd_dvd (hk : 0 < k) (J : Finset ι) (hJ : J.Nonempty) (hn : J.card ≤ k)
    (z : ι → ZMod q) (hz : ∀ i ∈ J, IsUnit (z i)) (v : Label q k)
    (hv : ∀ i ∈ J, label hk (z i) = v) :
    Nat.gcd q (∑ i ∈ J, z i).val ∣ k.factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  apply Nat.dvd_factorial (Nat.pow_pos hp.pos)
  by_contra! hgt
  have hka : Nat.log p k < a := by
    by_contra! hle
    exact (not_le_of_gt hgt) ((Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p hk.ne'))
  have hdg : depth p k ∣ Nat.gcd q (∑ i ∈ J, z i).val := Nat.pow_dvd_of_le_of_pow_dvd hka ha
  have hd := hdg.trans (Nat.gcd_dvd_left _ _)
  have hpd : p ∣ q := Nat.dvd_of_pow_dvd (by omega : 1 ≤ Nat.log p k + 1) hd
  let j : q.primeFactors := ⟨p, hp.mem_primeFactors' hpd⟩
  have hh := local_nonzero hk hp hd J hJ hn z hz (v j)
    (fun i hi => congrFun (hv i hi) j)
  apply hh
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact hdg.trans (Nat.gcd_dvd_right _ _)

/-- The comparison constant is independent of the modulus and the shift. -/
theorem order_lower (hk : 0 < k) (J : Finset ι) (hJ : J.Nonempty) (hn : J.card ≤ k)
    (z : ι → ZMod q) (hz : ∀ i ∈ J, IsUnit (z i)) (v : Label q k)
    (hv : ∀ i ∈ J, label hk (z i) = v) :
    q ≤ k.factorial * addOrderOf (∑ i ∈ J, z i) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos k) (gcd_dvd hk J hJ hn z hz v hv)
  rw [conductor]
  exact le_trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left q (∑ i ∈ J, z i).val)).symm.le
    (Nat.mul_le_mul_right _ h)

end BoxMoments.Repeated
