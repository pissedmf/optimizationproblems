module

public import BoxMoments.Arithmetic.Approximation
public import Mathlib.Data.Nat.Log

/-!
# Separating the highest band at a prime

The proof chooses the lower endpoint of one band at a time. Its
width bound is stated without subtraction, including for a singleton.
-/

@[expose] public section

namespace BoxMoments.Orientation

open Finset

variable {ι : Type*} {p a q r g : ℕ}

/-- There is a top band separated from lower levels by more than g.
Its lower endpoint is an occupied level. -/
theorem highest_band (b : ι → ℕ) (g : ℕ) (S : Finset ι) (hs : S.Nonempty) :
    ∃ j ∈ S, (∀ i ∈ S, b i < b j → b i + g < b j) ∧
      ∀ i ∈ S, b i + g ≤ b j + g * S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨i, hi, hmin⟩ := exists_min_image S b hs
    have hcard : g * S.card = g * (S.erase i).card + g := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hi]
    rcases (S.erase i).eq_empty_or_nonempty with hem | hne
    · refine ⟨i, hi, fun j hj h => (not_lt_of_ge (hmin j hj) h).elim, ?_⟩
      intro j hj
      have he : j = i := by
        by_contra h
        have hh := mem_erase.mpr ⟨h, hj⟩
        rw [hem] at hh
        contradiction
      subst j
      omega
    obtain ⟨j, hj, hsep, hwidth⟩ := ih (S.erase i) (erase_ssubset hi) hne
    have hjS := (mem_erase.mp hj).2
    have hupper (k : ι) (hk : k ∈ S) : b k + g ≤ b j + g * (S.erase i).card := by
      by_cases hki : k = i
      · subst k
        exact (Nat.add_le_add_right (hmin _ hjS) _).trans (hwidth _ hj)
      exact hwidth k (mem_erase.mpr ⟨hki, hk⟩)
    by_cases hgap : b i + g < b j
    · refine ⟨j, hjS, ?_, fun k hk => by have := hupper k hk; omega⟩
      intro k hk hkj
      by_cases hki : k = i
      · exact hki.symm ▸ hgap
      exact hsep k (mem_erase.mpr ⟨hki, hk⟩) hkj
    · exact ⟨i, hi, fun k hk h => (not_lt_of_ge (hmin k hk) h).elim,
        fun k hk => by have := hupper k hk; omega⟩

variable [NeZero q]

theorem order_of_scaled (x : ZMod q) {b D : ℕ} (hp : 0 < p)
    (hx : addOrderOf x = p^b) (hg : D < p^(g+1)) (hb : r + (g+1) ≤ b) :
    D < addOrderOf (p^r • x) := by
  have hd : addOrderOf x ∣ addOrderOf (p^r • x) * p^r := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← smul_smul, addOrderOf_nsmul_eq_zero]
  have ht := Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos _) (Nat.pow_pos hp)) hd
  rw [hx] at ht
  apply Nat.lt_of_mul_lt_mul_right (a := p^r)
  calc
    _ < p^(g+1) * p^r := Nat.mul_lt_mul_of_pos_right hg (Nat.pow_pos hp)
    _ = p^(r+(g+1)) := by rw [mul_comm, ← pow_add]
    _ ≤ p^b := Nat.pow_le_pow_right hp hb
    _ ≤ _ := ht

theorem order_lower (hp : p.Prime) (hq : q = p^a) (x : ZMod q)
    (h : p^r • x ≠ 0) : p^(r+1) ≤ addOrderOf x := by
  have hd : addOrderOf x ∣ p^a := hq ▸ conductor_dvd x
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hgt : r < b := by
    by_contra! hle
    exact h (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hb ▸ Nat.pow_dvd_pow p hle))
  rw [hb]
  exact Nat.pow_le_pow_right hp.pos hgt

omit [NeZero q] in
theorem scaled_zero (x : ZMod q) {b : ℕ} (hx : addOrderOf x = p^b) (hr : b ≤ r)
    (σ : Bool) : p^r • read σ x = 0 := by
  have h : p^r • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx]; exact Nat.pow_dvd_pow p hr)
  cases σ <;> simp [read, h]

omit [NeZero q] in
theorem read_scaled (σ : Bool) (x : ZMod q) (k u : ℕ) :
    read σ (k • u • x) = k • u • read σ x := by cases σ <;> simp [read]

/-- Low-level terms disappear when projecting to the high band. -/
theorem nonzero_band [DecidableEq ι] (J : Finset ι) (b : ι → ℕ)
    (T B k : ℕ) (hB : J.card ≤ B) (y : ι → ZMod q) (σ : ι → Bool)
    (hne : ∃ i ∈ J, T ≤ b i)
    (hlo : ∀ i ∈ J, b i < T → p^r • read (σ i) (y i) = 0)
    (hhi : ∀ i ∈ J, T ≤ b i → Small B (read (σ i) (k • p^r • y i))) :
    p^r • (∑ i ∈ J, read (σ i) (y i)) ≠ 0 := by
  let U := J.filter (fun i => T ≤ b i)
  have hu : U.Nonempty := by
    obtain ⟨i, hi, h⟩ := hne
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  have hs := small_sum U hu ((card_filter_le _ _).trans hB)
    (fun i => read (σ i) (k • p^r • y i))
    (fun i hi => hhi i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  intro h
  apply hs
  simp_rw [read_scaled]
  rw [← smul_sum, sum_subset (show U ⊆ J from filter_subset _ _) (by
        intro i hi hni
        exact hlo i hi (lt_of_not_ge fun he => hni (mem_filter.mpr ⟨hi, he⟩))),
    ← smul_sum, h, smul_zero]

end BoxMoments.Orientation
