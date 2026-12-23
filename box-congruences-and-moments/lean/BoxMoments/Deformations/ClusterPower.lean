module

public import BoxMoments.Deformations.ClusterCut
public import BoxMoments.Deformations.Reduction

/-!
# Pulling the clustered site through a Frobenius power

Only the new basis and the coordinates of the powered initial
section are needed. Integrality of the universal test polynomials
ensures that the same witnesses survive the pullback.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Dimension Poles Clustered Systems

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N e : ℕ} {S : Site k F α Λ K N}

structure PoleBasis (S : Site k F α Λ K N) (e : ℕ) where
  n : ι → ℕ
  b : BasisData n F
  independent : ∀ (x : Vector n k) i, value b x i = 0 → x i = 0
  bounded : ∀ (x : Vector n k) i, S.curve.bounded (e • S.poles i) (value b x i)
  initial : Variables n → k
  section_eq : ∀ i, value b (unpack initial) i = (S.sections S.initial i)^e

namespace PoleBasis

variable (A : PoleBasis S e) {φ : F →+* F}

theorem witness (hφ : ∀ x, φ x = x^e) (B : Witness.Base Λ) :
    Cluster.params (φ ∘ S.c) (value A.b (unpack A.initial)) B =
      (Cluster.params S.c (S.sections S.initial) B)^e := by
  have he : Cluster.params (φ ∘ S.c) (value A.b (unpack A.initial)) =
      φ.comp (Cluster.params S.c (S.sections S.initial)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Cluster.params]
    rintro (l|i) <;> simp [Cluster.params,A.section_eq,hφ]
  rw [he,RingHom.comp_apply,hφ]

theorem order_power (he : 0 < e) (P : Place k F) (x : F) :
    P.ord (x^e) = e * P.ord x := by
  by_cases hx : x = 0
  · rw [hx,zero_pow he.ne']
    simp [Place.ord,P.v.map_zero]
  exact P.pow hx _

def pull (he : 0 < e) (φ : F →+* F) (hφ : ∀ x, φ x = x^e) : Site k F α Λ K N where
  curve := S.curve
  n := A.n
  b := A.b
  poles i := e • S.poles i
  independent := A.independent
  bounded := A.bounded
  c := φ ∘ S.c
  initial := A.initial
  s := S.s
  q := S.q
  m p := e*S.m p
  pos p := Nat.mul_pos he (S.pos p)
  A p := e*S.A p
  parameter := S.parameter
  allowance p i := by
    rw [smul_apply,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (S.allowance p i)
  regular p j := by
    rw [Function.comp_apply,hφ,order_power he,Nat.cast_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (S.regular p j) (Int.natCast_nonneg _)
  test p hp := by
    rw [mul_left_comm] at hp
    obtain ⟨B,hB,h₁,h₂⟩ := S.test p (Nat.lt_of_mul_lt_mul_left hp)
    refine ⟨B,hB,?_⟩
    rw [A.witness hφ,order_power he,Nat.cast_mul]
    exact ⟨pow_ne_zero _ h₁,mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg _)⟩

theorem residual (he : 0 < e) (hφ : ∀ x, φ x = x^e) (p : Fin S.s) :
    (A.pull he φ hφ).data.residual N p = e * S.data.residual N p := by
  change e*S.m p - N*(e*S.A p) = e*(S.m p - N*S.A p)
  rw [Nat.mul_sub,mul_left_comm N]

theorem reduced (he : 0 < e) (hφ : ∀ x, φ x = x^e) :
    (A.pull he φ hφ).data.reduced N = e * S.data.reduced N := by
  rw [Cluster.Data.reduced,Cluster.Data.reduced,mul_sum]
  exact sum_congr rfl fun p _ => (congrArg (Nat.cast : ℕ → ℝ) (A.residual he hφ p)).trans
    (Nat.cast_mul _ _)

theorem weight (he : 0 < e) (hφ : ∀ x, φ x = x^e) (v : ι → ℕ) :
    Cluster.weight v (A.pull he φ hφ).data.heights = e * Cluster.weight v S.data.heights := by
  rw [Cluster.weight,Cluster.weight,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (v i:ℝ) * (Curve.degree (e • S.poles i) : ℝ) = _ * (_ * (Curve.degree (S.poles i) : ℝ))
  rw [Deformations.degree he,Nat.cast_mul,mul_left_comm]

theorem strict (he : 0 < e) (hφ : ∀ x, φ x = x^e) {ρ : ℝ} (h : S.data.Strict Λ N ρ) :
    (A.pull he φ hφ).data.Strict Λ N ρ := by
  intro v
  rw [A.weight he hφ,A.reduced he hφ,mul_left_comm (1-ρ)]
  exact mul_lt_mul_of_pos_left (h v) (Nat.cast_pos.mpr he)

end PoleBasis

end BoxMoments.Deformations
