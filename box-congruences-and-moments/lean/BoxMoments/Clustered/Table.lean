module

public import BoxMoments.Clustered.Linear

/-!
# Choosing a finite precision separately at each point

There are three cutoffs. They cover the equations, the divisor
budget for each basis space and the single surviving witness.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Clustered

open Poles Systems Dimension Expansion

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
def Sufficient (S : Site k F α Λ K N) (p : Fin S.s) (H : ℕ) : Prop :=
  N*S.A p < S.m p → ∃ B ∈ Witness.tests Λ K,
    Cluster.params S.c (S.sections S.initial) B ≠ 0 ∧
    (S.point p).ord (Cluster.params S.c (S.sections S.initial) B) ≤ S.A p ∧
    ∃ d Q, Clears B d Q ∧ S.A p*d + S.A p < H

theorem sufficient (S : Site k F α Λ K N) (p : Fin S.s) :
    ∃ H, S.m p + S.A p * (Cluster.degree Λ+1) ≤ H ∧ (∀ i, S.A p + S.data.h i < H) ∧
      Sufficient S p H := by
  have ha : ∃ h, ∀ H, h ≤ H → Sufficient S p H := by
    by_cases ht : N*S.A p < S.m p
    · obtain ⟨B,hB,h₁,h₂⟩ := S.test p ht
      obtain ⟨d,Q,hq⟩ := clear_exists B
      exact ⟨S.A p*d + S.A p + 1,fun _ hh _ => ⟨B,hB,h₁,h₂,d,Q,hq,hh⟩⟩
    exact ⟨0,fun _ _ h => (ht h).elim⟩
  obtain ⟨h,hh⟩ := ha
  refine ⟨max (S.m p + S.A p * (Cluster.degree Λ+1)) (max (S.A p + univ.sup S.data.h + 1) h),
    le_max_left _ _,fun i => ?_,hh _ ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hi : S.data.h i ≤ univ.sup S.data.h := le_sup (mem_univ i)
  omega

structure Table (S : Site k F α Λ K N) (p : Fin S.s) where
  H : ℕ
  equations : S.m p + S.A p * (Cluster.degree Λ+1) ≤ H
  sections : ∀ i, S.A p + S.data.h i < H
  witness : Sufficient S p H
  b : BasisData S.n k[X]
  c : Entries Λ → k[X]
  basis : ∀ i j, (S.parameter p).Trace H ((S.parameter p).t ^ S.A p * S.b i j) (b i j)
  coeffs : ∀ l, (S.parameter p).Trace H ((S.parameter p).t ^ S.A p * S.c l) (c l)

theorem table (S : Site k F α Λ K N) (p : Fin S.s) : Nonempty (Table S p) := by
  obtain ⟨H,he,hs,hw⟩ := sufficient S p
  choose b hb using fun i j => (S.parameter p).approximate H (S.basis_regular p i j)
  choose c hc using fun l => (S.parameter p).approximate H (S.coefficient_regular p l)
  exact ⟨⟨H,he,hs,hw,b,c,hb,hc⟩⟩

namespace Table

variable (T : Table S p)

def read {R : Type*} [CommRing R] (f : k →+* R) (x : Variables S.n → R) (i : ι) :=
  linear (T.b i) f (fun j => x ⟨i,j⟩)

def base := T.read (RingHom.id k) S.initial

theorem approximation (x : Variables S.n → k) (i : ι) :
    (S.parameter p).Trace T.H ((S.parameter p).t ^ S.A p * S.sections x i)
      (T.read (RingHom.id k) x i) := by
  rw [Site.sections,value,mul_sum,read,linear]
  refine Place.Parameter.Trace.sum fun j _ => ?_
  rw [mul_left_comm,Polynomial.map_id]
  exact (Place.Parameter.Trace.const _).mul (T.basis i j)

theorem equation {x : Variables S.n → k} (hx : x ∈ S.locus) (j : Λ) :
    ∀ n < S.m p + S.A p * (Cluster.degree Λ+1),
    (row (X ^ S.A p) T.c j (T.read (RingHom.id k) x)).coeff n = 0 :=
  Place.Parameter.contact T.coeffs (T.approximation x) (hx p j) T.equations

theorem detection (hp : N*S.A p < S.m p) :
    ∃ B ∈ Witness.tests Λ K, ∃ d Q, Clears B d Q ∧ ∃ n ≤ S.A p*d + S.A p,
      (withDen (X ^ S.A p) (Sum.elim T.c T.base) Q).coeff n ≠ 0 := by
  obtain ⟨B,hB,hx,ho,d,Q,hq,hh⟩ := T.witness hp
  refine ⟨B,hB,d,Q,hq,Place.Parameter.witness (T := S.parameter p)
    (f := Sum.elim S.c (S.sections S.initial)) hq ?_ hx ho hh⟩
  rintro (l|i)
  · exact T.coeffs l
  exact T.approximation S.initial i

end Table

end BoxMoments.Clustered
