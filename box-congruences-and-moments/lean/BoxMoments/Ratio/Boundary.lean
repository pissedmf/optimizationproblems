module

public import BoxMoments.Ratio.Linear

/-!
# Explicit identities in all bidegrees with a linear factor
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local.Ratio

variable {R : Type*} [CommRing R]

theorem left_member {F : R[X]} (hf : Linear F) (G : R[X]) (n : ℕ) :
    element 1 n n 1 1 n (line n) F G ∈ budgetIdeal 1 n n 1 (line n).natDegree F G := by
  let I := changes F ⊔ changes G
  let J := changes (F*G)
  let L := pairIdeal (topPair 1 n n 1 F G)
  have hi : F.coeff 1 ∈ I := (show changes F ≤ I from le_sup_left) (change_mem F 0)
  have hj := left_relation hf G n
  have hl : G.coeff n * F.coeff 0^n ∈ L := by
    have hu : (topPair 1 n n 1 F G).2 ∈ L :=
      Ideal.subset_span (by simp)
    simpa only [topPair,pow_one] using hu
  have hm := (I * J * L).mul_mem_left (G.coeff 0^n)
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul hi hj) hl)
  rw [budgetIdeal,line_degree,pow_one]
  convert hm using 1
  unfold element
  push_cast
  ring

theorem right_member (F : R[X]) {G : R[X]} (hg : Linear G) (m : ℕ) :
    element m 1 1 m 1 m (line m) F G ∈ budgetIdeal m 1 1 m (line m).natDegree F G := by
  let I := changes F ⊔ changes G
  let J := changes (F*G)
  let L := pairIdeal (topPair m 1 1 m F G)
  have hi : G.coeff 1 ∈ I := (show changes G ≤ I from le_sup_right) (change_mem G 0)
  have hj := right_relation F hg m
  have hl : F.coeff m * G.coeff 0^m ∈ L := by
    have hu : (topPair m 1 1 m F G).1 ∈ L :=
      Ideal.subset_span (by simp)
    simpa only [topPair,pow_one] using hu
  have hm := (I * J * L).mul_mem_left (F.coeff 0^m)
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul hi hj) hl)
  rw [budgetIdeal,line_degree,pow_one]
  convert hm using 1
  unfold element
  push_cast
  ring

theorem linear_left (n : ℕ) : Identity 1 n (line n) 1 n := by
  unfold Identity
  simp only [Nat.gcd_one_right,Nat.div_one]
  exact IntegralOver.of_mem (left_member (generic_linear false) _ _)

theorem linear_right (m : ℕ) : Identity m 1 (line m) 1 m := by
  unfold Identity
  simp only [Nat.gcd_one_left,Nat.div_one]
  exact IntegralOver.of_mem (right_member _ (generic_linear true) _)

def linearLeft (n : ℕ) : Certificate 1 n :=
  ⟨line n,1,1,Nat.one_pos,Nat.one_pos,line_constant _,line_bezout _,(linear_left n).divides.oriented⟩

def linearRight (m : ℕ) : Certificate m 1 :=
  ⟨line m,1,1,Nat.one_pos,Nat.one_pos,line_constant _,line_bezout _,(linear_right m).divides.oriented⟩

/-- This alternative route reduces the identity to bidegrees above one. -/
def Higher : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∃ (P : ℤ[X]) (Δ L e : ℕ), 0 < Δ ∧ 0 < L ∧
    P.coeff 0 ≠ 0 ∧ Bezout P Δ ∧ Identity m n P L e

theorem all_certificates (h : Higher) : Certificates := by
  intro m n hm hn
  by_cases hx : m = 1
  · subst m; exact ⟨linearLeft n⟩
  by_cases hy : n = 1
  · subst n; exact ⟨linearRight m⟩
  obtain ⟨P,Δ,L,e,hΔ,hL,hp,he,hi⟩ := h m n (by omega) (by omega)
  exact ⟨⟨P,Δ,L,hΔ,hL,hp,he,hi.divides.oriented⟩⟩

theorem integer_leading (h : Higher) : LeadingBound := leading_bound (all_certificates h)

theorem two_moments (h : ∀ d, Patch.ChartSupply d) (hc : Higher)
    (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) : TwoLists :=
  moments h (integer_leading hc) hp

end BoxMoments.Pairing.Local.Ratio
