module

public import BoxMoments.Parameters.Comparison
public import BoxMoments.Expansion.Local
public import BoxMoments.Dimension.Family
public import BoxMoments.Poles.Divisor

/-!
# One locus of high contacts

The scalar variables are coefficients in a basis of a space of
functions with bounded poles. At each marked point the data are the
ordinary order inequalities on the curve. The test on the witness
is needed only where some contact remains after the loss.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Clustered

open Poles Systems Dimension Witness

structure Site (k F α : Type*) [Field k] [Field F] [Algebra k F]
    {ι : Type*} [Fintype ι] (Λ : Finset (ι → ℕ)) (K N : ℕ) where
  curve : Curve k F α
  n : ι → ℕ
  b : BasisData n F
  poles : ι → α →₀ ℕ
  independent : ∀ (x : Vector n k) i, value b x i = 0 → x i = 0
  bounded : ∀ (x : Vector n k) i, curve.bounded (poles i) (value b x i)
  c : Entries Λ → F
  initial : Variables n → k
  s : ℕ
  q : Fin s ↪ α
  m : Fin s → ℕ
  pos : ∀ p, 0 < m p
  A : Fin s → ℕ
  parameter : ∀ p, (curve.place (q p)).Parameter
  allowance : ∀ p i, poles i (q p) ≤ A p
  regular : ∀ p l, -(A p:ℤ) ≤ (curve.place (q p)).ord (c l)
  test : ∀ p, N*A p < m p → ∃ B ∈ tests Λ K,
    Cluster.params c (value b (unpack initial)) B ≠ 0 ∧
    (curve.place (q p)).ord (Cluster.params c (value b (unpack initial)) B) ≤ A p

namespace Site

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} (S : Site k F α Λ K N)

def data : Cluster.Data ι :=
  ⟨S.s,S.m,S.pos,S.A,fun i => Curve.degree (S.poles i)⟩

abbrev point (p : Fin S.s) := S.curve.place (S.q p)

def sections (x : Variables S.n → k) := value S.b (unpack x)

def locus := {x : Variables S.n → k | ∀ p j,
  (S.point p).atLeast (S.m p) (Cluster.value S.c j (S.sections x))}

theorem bounded_basis (i : ι) (j : Fin (S.n i)) : S.curve.bounded (S.poles i) (S.b i j) := by
  classical
  let y : Variables S.n → k := fun u => if u = ⟨i,j⟩ then 1 else 0
  have he : value S.b (unpack y) i = S.b i j := by
    rw [Poles.value,sum_eq_single j]
    · simp [unpack,y]
    · intro l _ hl
      simp [unpack,y,hl]
    simp
  exact he ▸ S.bounded (unpack y) i

theorem basis_regular (p : Fin S.s) (i : ι) (j : Fin (S.n i)) :
    (S.point p).atLeast 0 ((S.parameter p).t ^ S.A p * S.b i j) := by
  apply (S.parameter p).regularize
  exact (neg_le_neg (Int.ofNat_le.mpr (S.allowance p i))).trans (S.bounded_basis i j _)

theorem coefficient_regular (p : Fin S.s) (l : Entries Λ) :
    (S.point p).atLeast 0 ((S.parameter p).t ^ S.A p * S.c l) :=
  (S.parameter p).regularize (S.regular p l)

end Site

end BoxMoments.Clustered
