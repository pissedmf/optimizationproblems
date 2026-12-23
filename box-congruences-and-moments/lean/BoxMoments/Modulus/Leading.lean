module

public import BoxMoments.Modulus.Bounds

/-!
# Changing the equation in the partial coefficient test

This proves Lemma 5.1 with a bound on the new modulus uniform in the
original one, the box, and the number of sites.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Zero R]

def restrict (d : ι → ℕ) (c : Coeff ι R) (j : Grid.rect d) := c j.val

def extend (d : ι → ℕ) (v : Grid.rect d → R) : Coeff ι R :=
  fun e => if h : e ∈ Grid.rect d then v ⟨e,h⟩ else 0

@[simp] theorem restrict_extend (d : ι → ℕ) (v : Grid.rect d → R) :
    restrict d (extend d v) = v := by
  funext j
  simp [restrict,extend,j.property]

theorem evaluate {q : ℕ} (d : ι → ℕ) (c : Coeff ι (ZMod q)) (J : Finset ι) (x : ι → ℤ) :
    atRow (row d J x) (restrict d c) = atSite d c J x := by
  rw [atRow,atSite,Grid.top,sum_subtype (Grid.rect d) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun e _ => ?_
  rw [row,restrict,Int.cast_prod,mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Grid.factor,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_pow]

theorem reduce (d : ι → ℕ) (γ : ℝ) :
    ∃ b : ℕ, ∀ q : ℕ, 1 < q → ∀ (c : Coeff ι (ZMod q)) (H : ι → ℕ),
      (∀ i, 0 < H i) → 2 ≤ boxSize H → ∀ E ⊆ sites 0 H,
      (∀ x ∈ E, Leading.Strong d c H γ x) →
      ∃ N : ℕ, 1 < N ∧ N ≤ boxSize H ^ b ∧
        ∃ v : Grid.rect d → ZMod N, ∀ x ∈ E, Leading.Strong d (extend d v) H γ x := by
  obtain ⟨k,hk⟩ := exists_nat_gt γ
  obtain ⟨b,hb⟩ := PolynomialSize.bound_size (Fintype.card (Grid.rect d)) ((∑ i, d i)+k)
  refine ⟨b,?_⟩
  intro q hq c H hH hm E he hg
  have : NeZero q := ⟨by omega⟩
  let B := boxSize H ^ ((∑ i, d i)+k)
  let A := row d ∅ '' (E : Set (ι → ℤ))
  have h₁ (a : Row (Grid.rect d)) (ha : a ∈ A) : atRow a (restrict d c) = 0 := by
    obtain ⟨x,hx,rfl⟩ := ha
    rw [evaluate]
    exact (hg x hx).1
  have h₂ (a : Row (Grid.rect d)) (ha : a ∈ A) : Small B a := by
    obtain ⟨x,hx,rfl⟩ := ha
    exact row_bound d hH (he hx) ∅ k
  obtain ⟨N,v,hn,hu,hv,hw⟩ := orders A (restrict d c) h₁ h₂
  refine ⟨N,hn,hu.trans (hb _ hm),v,?_⟩
  intro x hx
  constructor
  · rw [← evaluate,restrict_extend]
    exact hv _ ⟨x,hx,rfl⟩
  intro J hj
  rw [← evaluate,restrict_extend]
  have hl := hw _ (row_bound d hH (he hx) J k)
  rw [evaluate] at hl
  refine le_trans ?_ (Nat.cast_le.mpr hl)
  rw [Nat.cast_min]
  exact le_min (budget_bound d hH J hk.le) ((hg x hx).2 J hj)

end BoxMoments.Modulus
