module

public import BoxMoments.Deformations.ClusterPower
public import BoxMoments.PathGeometry.Movement

/-!
# The clustered comparison classes on a reduced source curve

All degree identifications are made on the original reduced curve.
The shared contact condition on the Hom chart is paid once. Its
remaining cost after amplification is the explicit term in the
first comparison class.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Clustered Normalization PathGeometry

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K N r : ℕ}

structure ClusterBase (Λ : Finset (ι → ℕ)) (K N r : ℕ) where
  S : Source
  profile : Profile
  f : ℕ
  site : Fin r → Site S.k S.F S.α Λ K N
  common : ∀ j, ∑ p, (site j).m p = f

namespace ClusterBase

variable (B : ClusterBase Λ K N r)

def classes (ρ : ℝ) : Option (Labels Λ r) → ℝ
  | none => B.profile.degree + (1 + r*(Fintype.card ι:ℝ)*Cluster.rate K) * B.f
  | some (j,v) => Cluster.weight v.val (B.site j).data.heights -
      (1-ρ)*(B.site j).data.reduced N

def residual := (Fintype.card ι:ℝ) * ∑ j, ((B.site j).s:ℝ)

def e (n : ℕ) := B.S.p^(B.S.b*n)

theorem positive (n : ℕ) : 0 < B.e n := pow_pos B.S.prime.pos _

def power (n : ℕ) := iterateFrobenius B.S.F B.S.p (B.S.b*n)

theorem after (n : ℕ) (x : B.S.F) : B.power n x = x^(B.e n) := iterateFrobenius_def B.S.p (B.S.b*n) x

def pulled (n : ℕ) (j : Fin r) (A : PoleBasis (B.site j) (B.e n)) :=
  A.pull (B.positive n) (B.power n) (B.after n)

structure Amplified (B : ClusterBase Λ K N r) (n : ℕ) where
  chart : Chart B.S.k B.profile (B.e n) (B.e n * B.f)
  tangent : Tangent chart
  basis : ∀ j, PoleBasis (B.site j) (B.e n)
  recovery : Recovery chart.family (fun j => (B.pulled n j (basis j)).locus)
    (fun j => (basis j).initial)

namespace Amplified

variable {B} {n : ℕ} (D : B.Amplified n)

def site (j : Fin r) := B.pulled n j (D.basis j)

theorem total (j : Fin r) : (D.site j).data.total = (B.e n:ℝ) * B.f := by
  change (∑ p, ((B.e n * (B.site j).m p:ℕ):ℝ)) = _
  rw [← Nat.cast_sum,← mul_sum,B.common,Nat.cast_mul]

theorem cost (hk : 0 < K) (j : Fin r) :
    (expense (D.site j):ℝ) ≤ (Fintype.card ι:ℝ) *
      (Cluster.rate K * (B.e n * (B.f:ℝ)) + (B.site j).s) := by
  have he := (D.site j).expense_bound hk le_rfl
  rw [D.total] at he
  exact he

variable [DecidableEq ι] {ρ : ℚ}

include D in
theorem bound (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) (P : Cluster.Precision Λ K ρ N)
    (ha : ∀ l, B.classes ρ (some l) < 0) :
    -(B.e n:ℝ) * B.classes ρ none + B.profile.constant ≤ B.residual := by
  have hs (j) : (D.site j).data.Strict Λ N ρ :=
    (D.basis j).strict (B.positive n) (B.after n) (fun v => sub_neg.mp (ha (j,v)))
  have ht := (cluster_cut hΛ hd hk hr hr' P hs D.tangent D.recovery).trans
    (sum_le_sum (s := univ) fun j _ => D.cost hk j)
  rw [Nat.cast_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [classes,residual]
  linarith only [ht]

end Amplified

end ClusterBase

end BoxMoments.Deformations
