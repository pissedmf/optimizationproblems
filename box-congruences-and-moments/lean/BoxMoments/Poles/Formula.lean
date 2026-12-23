module

public import BoxMoments.Polynomial.Grid

/-!
# The top coefficient on a boundary stratum

Homogenize separately in the remaining coordinates. Setting all
denominators in A to zero extracts the top coefficient in A. The
identity remains valid if some of the top coefficients vanish.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles

variable {ι R T : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing T]
    (d : ι → ℕ) (c : Coeff ι R) (J A : Finset ι)

def factor (u s : ι → R) (i : ι) (l : ℕ) : R :=
  if i ∈ J then (if l = d i then 1 else 0) else (u i)^l * (s i)^(d i-l)

def equation (u s : ι → R) : R :=
  ∑ e ∈ Grid.rect d, c e * ∏ i, factor d J u s i (e i)

theorem map_equation (u s : ι → R) (φ : R →+* T) :
    φ (equation d c J u s) = equation d (φ ∘ c) J (φ ∘ u) (φ ∘ s) := by
  simp [equation,factor,map_sum,map_prod,apply_ite φ]

omit [Fintype ι] in
theorem factor_eq (u s x : ι → R) (hd : Disjoint J A)
    (ha : ∀ i ∈ A, s i = 0) (hv : ∀ i ∉ J ∪ A, u i = s i * x i)
    (i : ι) (l : ℕ) (hl : l ≤ d i) :
    factor d J u s i l =
      (if i ∈ A then u i ^ d i else 1) *
      (if i ∈ J ∪ A then 1 else s i ^ d i) * Grid.factor d (J ∪ A) x i l := by
  by_cases hj : i ∈ J
  · have h := disjoint_left.mp hd hj
    simp [factor,Grid.factor,hj,h]
  by_cases hi : i ∈ A
  · by_cases he : l = d i
    · simp [factor,Grid.factor,hj,hi,he]
    have hp : d i - l ≠ 0 := by omega
    simp [factor,Grid.factor,hj,hi,he,ha i hi,zero_pow hp]
  have h : i ∉ J ∪ A := by simp [hi,hj]
  simp only [factor,Grid.factor,ite_eq_right hj,ite_eq_right hi,ite_eq_right h,one_mul,hv i h,mul_pow]
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hl]

theorem extract (u s x : ι → R) (hd : Disjoint J A)
    (ha : ∀ i ∈ A, s i = 0) (hv : ∀ i ∉ J ∪ A, u i = s i * x i) :
    equation d c J u s =
      (∏ i ∈ A, u i ^ d i) * (∏ i ∈ (J ∪ A)ᶜ, s i ^ d i) * Grid.top d c (J ∪ A) x := by
  rw [equation,Grid.top,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hh := Grid.mem_rect.mp he
  rw [prod_congr rfl (fun i _ => factor_eq d J A u s x hd ha hv i _ (hh i)),prod_mul_distrib,
    prod_mul_distrib,← prod_filter]
  have h₁ : univ.filter (fun i => i ∈ A) = A := by ext; simp
  have h₂ : (∏ i, if i ∈ J ∪ A then 1 else s i ^ d i) = ∏ i ∈ (J ∪ A)ᶜ, s i ^ d i := by
    have he : (J ∪ A)ᶜ = univ.filter (fun i => i ∉ J ∪ A) := by ext; simp
    rw [he,prod_filter]
    simp only [ite_not]
  simp only [h₁,h₂]
  ring

end BoxMoments.Poles
