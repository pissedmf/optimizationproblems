module

public import BoxMoments.Modulus.Separate

/-!
# Replacing the modulus

On a row annihilating the remaining columns the new rational functional
agrees with the old one. On every other small row a small nonzero
integer is detected by a second denominator. That denominator can be
chosen as a polynomial in the entry bound, without a primality condition.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

variable {κ : Type*} [Fintype κ]

def price (n B M : ℕ) :=
  B * (n * (n * B * M) * ((n * B * M + 1) ^ n)) + 2

def bound (n B : ℕ) :=
  let M := (2 * (n*B) + 1) ^ (3 ^ n)
  M * price n B M

variable {q d : ℤ} {A : Set (Row κ)} {u y a : Row κ} {R : κ → Row κ} {B M D : ℕ}

theorem exact_row (h : Result A q u M d y R) (hk : ∀ j, a ⬝ᵥ R j = 0) :
    d * (a ⬝ᵥ u) = q * (a ⬝ᵥ y) := by
  simpa only [test,hk,mul_zero,sum_const_zero,add_zero] using h.conserve a

theorem solution (h : Result A q u M d y R) (hq : q ≠ 0) (ha : a ∈ A)
    (hu : q ∣ a ⬝ᵥ u) (z : Row κ) :
    ((D * d.natAbs : ℕ) : ℤ) ∣ a ⬝ᵥ ((D : ℤ) • y + expansion R z) := by
  have hk := h.kill a ha
  have he := exact_row h hk
  obtain ⟨v,hv⟩ := hu
  rw [hv,mul_left_comm] at he
  have hh := mul_left_cancel₀ hq he
  rw [Int.natCast_mul,dotProduct_add,dotProduct_smul,smul_eq_mul,test]
  simp only [hk,mul_zero,sum_const_zero,add_zero]
  exact mul_dvd_mul (dvd_refl _) (Int.natAbs_dvd.mpr ⟨v,hh.symm⟩)

theorem detect {n : ℕ} (hn : 0 < n) (hb : n ≤ B) {r s : ℤ}
    (hr : B * r.natAbs < D) (h : ((D * d.natAbs : ℕ) : ℤ) ∣ (n : ℤ) * (D * s + r)) :
    r = 0 ∧ d ∣ (n : ℤ) * s := by
  rw [Int.natCast_mul,mul_add,mul_left_comm (n : ℤ) (D : ℤ)] at h
  have hd : (D : ℤ) ∣ (n : ℤ) * r :=
    (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans h)
  have hz : r = 0 := by
    by_contra he
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (by positivity) he))
      (Int.natCast_dvd.mp hd)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hl
    exact hr.not_ge (hl.trans (Nat.mul_le_mul_right _ hb))
  rw [hz,mul_zero,add_zero] at h
  have hp : 0 < D := Nat.zero_le _ |>.trans_lt hr
  exact ⟨hz,Int.natAbs_dvd.mp ((mul_dvd_mul_iff_left (by positivity : (D : ℤ) ≠ 0)).mp h)⟩

theorem replace (A : Set (Row κ)) (hq : q ≠ 0) (ha : ∀ a ∈ A, q ∣ a ⬝ᵥ u)
    (hb : ∀ a ∈ A, Small B a) :
    ∃ (N : ℕ) (v : Row κ), 1 < N ∧ N ≤ bound (Fintype.card κ) B ∧
      (∀ a ∈ A, (N : ℤ) ∣ a ⬝ᵥ v) ∧
      ∀ a : Row κ, Small B a → ∀ n : ℕ, 0 < n → n ≤ B →
        (N : ℤ) ∣ (n : ℤ) * (a ⬝ᵥ v) → q ∣ (n : ℤ) * (a ⬝ᵥ u) := by
  let m := Fintype.card κ
  let M := (2 * (m*B) + 1) ^ (3 ^ m)
  let D := price m B M
  obtain ⟨d,y,R,h⟩ := columns A ha hb (2 * (m*B) + 1) (by omega) (Nat.le_succ _)
  obtain ⟨z,hz,he⟩ := separate (κ := κ) (m * B * M)
  have hp : 1 < D := Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left ..)
  have hd := Int.natAbs_pos.mpr h.ne
  refine ⟨D * d.natAbs,(D : ℤ) • y + expansion R z,hp.trans_le (Nat.le_mul_of_pos_right _ hd),
    (mul_comm _ _).le.trans (Nat.mul_le_mul_right _ h.size),
    fun a hm => solution h hq hm (ha a hm) z,?_⟩
  intro a hsmall n hn hnb hg
  let w := fun j => a ⬝ᵥ R j
  have hw : Small (m * B * M) w := fun j => dot_bound hsmall (h.small j)
  have hx : a ⬝ᵥ expansion R z = w ⬝ᵥ z := by
    rw [test,dotProduct_comm w]
    rfl
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,hx] at hg
  have hr : B * (w ⬝ᵥ z).natAbs < D :=
    (Nat.mul_le_mul_left _ (dot_bound hw hz)).trans_lt (Nat.lt_add_of_pos_right (by decide))
  obtain ⟨hzero,v,hv⟩ := detect hn hnb hr hg
  have hk (j : κ) : a ⬝ᵥ R j = 0 := congrFun (he w hw hzero) j
  have hh := exact_row h hk
  refine ⟨v,mul_left_cancel₀ h.ne ?_⟩
  calc
    _ = (n : ℤ) * (d * (a ⬝ᵥ u)) := by ring
    _ = q * ((n : ℤ) * (a ⬝ᵥ y)) := by rw [hh]; ring
    _ = _ := by rw [hv]; ring

end BoxMoments.Modulus
