module

public import BoxMoments.Cluster.Roots

/-!
# Selection of an escaping coordinate and a contact point

The normalization supplies growth one for a monomial. A strict
deficit in every monomial's pole budget forces a coordinate of
excessive growth. The zero divisor of its leading section locates
the required point of the contact divisor.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Cluster

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {ρ : ℝ} {N : ℕ}

def R (ρ : ℝ) := 1 + ρ/4

def eta (Λ : Finset (ι → ℕ)) (ρ : ℝ) := 3*ρ/(4*degree Λ)

def weight (e : ι → ℕ) (u : ι → ℝ) := ∑ j, (e j : ℝ) * u j

structure Data (ι : Type*) where
  s : ℕ
  m : Fin s → ℕ
  pos : ∀ p, 0 < m p
  A : Fin s → ℕ
  h : ι → ℕ

namespace Data

variable (D : Data ι)
def residual (N : ℕ) (p : Fin D.s) := D.m p - N * D.A p
def reduced (N : ℕ) : ℝ := ∑ p, (D.residual N p : ℝ)
def total : ℝ := ∑ p, (D.m p : ℝ)
def heights (i : ι) : ℝ := D.h i

def Strict (Λ : Finset (ι → ℕ)) (N : ℕ) (ρ : ℝ) : Prop :=
  ∀ e : Λ, weight e.val D.heights < (1-ρ)*D.reduced N

variable {D}

theorem positive (h : D.Strict Λ N ρ) (e : Λ) (hr : ρ < 1) : 0 < D.reduced N := by
  have hs : 0 ≤ weight e.val D.heights :=
    sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact pos_of_mul_pos_right (hs.trans_lt (h e)) (by linarith)

theorem factor {u : ι → ℝ} (h : D.Strict Λ N ρ) (hr : 0 < ρ) (hr' : ρ < 1)
    (hd : 0 < degree Λ) (e : Λ) (he : weight e.val u = 1) :
    ∃ i, eta Λ ρ + R ρ * D.heights i / D.reduced N < u i := by
  by_contra! hh
  have hp := positive h e hr'
  have hb : weight e.val u ≤
      (∑ j, (e.val j : ℝ))*eta Λ ρ + R ρ * weight e.val D.heights / D.reduced N := by
    unfold weight
    rw [sum_mul,mul_sum,sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  have hdeg : (∑ j, (e.val j : ℝ)) ≤ degree Λ := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (le_sup e.property)
  have heta : 0 < eta Λ ρ := by unfold eta; positivity
  have hc := mul_le_mul_of_nonneg_right hdeg heta.le
  have heq : (degree Λ : ℝ) * eta Λ ρ = 3*ρ/4 := by
    unfold eta
    field_simp
  have hf : R ρ * weight e.val D.heights / D.reduced N < R ρ * (1-ρ) := by
    rw [div_lt_iff₀ hp,mul_assoc]
    exact mul_lt_mul_of_pos_left (h e) (by unfold R; positivity)
  rw [heq] at hc
  unfold R at hb hf
  nlinarith

omit [Fintype ι] in
theorem locate (D : Data ι) {i : ι} (hp : 0 < D.reduced N)
    (ord : Fin D.s → ℕ) (ho : ∑ p, ord p ≤ D.h i) :
    ∃ p, 0 < D.residual N p ∧ (ord p : ℝ) * D.reduced N ≤ D.m p * D.heights i := by
  by_contra! hh
  have hv : ∃ p, 0 < D.residual N p := by
    by_contra! hz
    have he (p) := Nat.eq_zero_of_le_zero (hz p)
    simp [reduced,he] at hp
  obtain ⟨p,hp'⟩ := hv
  have ht (q) (hq : 0 < D.residual N q) :
      (D.residual N q : ℝ) * D.heights i < ord q * D.reduced N :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
      (Nat.cast_nonneg _)) (hh q hq)
  have hl : ∑ q, (D.residual N q : ℝ) * D.heights i < ∑ q, (ord q : ℝ) * D.reduced N := by
    apply sum_lt_sum _ ⟨p,mem_univ p,ht p hp'⟩
    intro q _
    by_cases hq : 0 < D.residual N q
    · exact (ht q hq).le
    rw [Nat.eq_zero_of_le_zero (not_lt.mp hq),Nat.cast_zero,zero_mul]
    positivity
  rw [← sum_mul,← sum_mul,← Nat.cast_sum (f := ord)] at hl
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho : (↑(∑ p,ord p) : ℝ) ≤ _) hp.le
  unfold reduced heights at *
  linarith

end Data

end BoxMoments.Cluster
