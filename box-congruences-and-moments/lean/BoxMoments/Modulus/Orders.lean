module

public import BoxMoments.Modulus.Replacement
public import BoxMoments.Counting.Leading

/-!
# Polynomial cost and preservation of truncated orders
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

/-- Growth in the volume parameter M. -/
def PolynomialSize (f : ℕ → ℕ) : Prop := ∃ b : ℕ, ∀ M : ℕ, 2 ≤ M → f M ≤ M^b

namespace PolynomialSize

variable {f g : ℕ → ℕ}

theorem const (n : ℕ) : PolynomialSize (fun _ => n) :=
  ⟨n,fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩

theorem mul (hf : PolynomialSize f) (hg : PolynomialSize g) :
    PolynomialSize (fun M => f M * g M) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun M h => by rw [pow_add]; exact Nat.mul_le_mul (ha M h) (hb M h)⟩

theorem add (hf : PolynomialSize f) (hg : PolynomialSize g) :
    PolynomialSize (fun M => f M + g M) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b + 1,fun M h => ?_⟩
  have hp : M > 0 := by omega
  apply (Nat.add_le_add ((ha M h).trans (Nat.pow_le_pow_right hp (le_max_left a b)))
    ((hb M h).trans (Nat.pow_le_pow_right hp (le_max_right a b)))).trans
  rw [← mul_two,pow_succ]
  exact Nat.mul_le_mul_left _ h

theorem power (hf : PolynomialSize f) (k : ℕ) : PolynomialSize (fun M => f M ^ k) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*k,fun M h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha M h) _⟩

theorem bound_size (n b : ℕ) : PolynomialSize (fun M => bound n (M^b)) := by
  have hB : PolynomialSize (fun M => M^b) := ⟨b,fun _ _ => le_rfl⟩
  have hM := (((const 2).mul ((const n).mul hB)).add (const 1)).power (3^n)
  have hW := ((const n).mul hB).mul hM
  exact hM.mul ((hB.mul (((const n).mul hW).mul ((hW.add (const 1)).power n))).add (const 2))

end PolynomialSize

variable {κ : Type*} [Fintype κ] {q N B : ℕ}

def atRow (a : Row κ) (u : κ → ZMod q) : ZMod q := ∑ j, (a j : ZMod q) * u j

theorem cast_dot (q : ℕ) (a u : Row κ) :
    ((a ⬝ᵥ u : ℤ) : ZMod q) = atRow a (fun j => (u j : ZMod q)) := by
  simp only [dotProduct,atRow,Int.cast_sum,Int.cast_mul]

theorem cast_annihilator (q : ℕ) (a u : Row κ) (n : ℕ) :
    (q : ℤ) ∣ (n : ℤ) * (a ⬝ᵥ u) ↔
      n • atRow a (fun j => (u j : ZMod q)) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast,cast_dot,nsmul_eq_mul]

theorem orders [NeZero q] (A : Set (Row κ)) (u : κ → ZMod q)
    (ha : ∀ a ∈ A, atRow a u = 0) (hb : ∀ a ∈ A, Small B a) :
    ∃ (N : ℕ) (v : κ → ZMod N), 1 < N ∧ N ≤ bound (Fintype.card κ) B ∧
      (∀ a ∈ A, atRow a v = 0) ∧
      ∀ a : Row κ, Small B a → min B (addOrderOf (atRow a u)) ≤ addOrderOf (atRow a v) := by
  let w := fun j => ((u j).val : ℤ)
  have hw : (fun j => (w j : ZMod q)) = u := by ext j; simp [w]
  have hz (a) (h : a ∈ A) : (q : ℤ) ∣ a ⬝ᵥ w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,cast_dot,hw,ha a h]
  obtain ⟨N,v,hn,hu,hv,ht⟩ := replace A (by exact_mod_cast (NeZero.ne q) : (q : ℤ) ≠ 0) hz hb
  have : NeZero N := ⟨by omega⟩
  refine ⟨N,fun j => (v j : ZMod N),hn,hu,?_,?_⟩
  · intro a h
    rw [← cast_dot,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hv _ h
  intro a hab
  let n := addOrderOf (atRow a (fun j => (v j : ZMod N)))
  have hp : 0 < n := addOrderOf_pos _
  by_cases he : B ≤ n
  · exact (min_le_left _ _).trans he
  have hd := ht a hab n hp (le_of_not_ge he) ((cast_annihilator ..).mpr (addOrderOf_nsmul_eq_zero _))
  rw [cast_annihilator,hw,← addOrderOf_dvd_iff_nsmul_eq_zero] at hd
  exact (min_le_right _ _).trans (Nat.le_of_dvd hp hd)

end BoxMoments.Modulus
