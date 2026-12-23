module

public import BoxMoments.Surface.GlobalCone

/-!
# The global four-pencil calculation

Compute the classes from the affine volume form, the reduced pole
boundary and the four rational functions. Then pass to the pullback
basis for the two successive blowups. The closed effective cone in
the target is defined using all prime divisors.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Tower

variable (B : Tower E F)

def K := ∑ A, (-(canonicalPole A:ℝ)) • B.prime A

def D := ∑ A, (if 0 < ∑ i, (chart A i).natDegree then (1:ℝ) else 0) • B.prime A

def H := ∑ i, ∑ A, ((chart A i).natDegree:ℝ) • B.prime A

theorem all (A : Label) : 0 < ∑ i, (chart A i).natDegree := by
  rw [pole_sum]
  have := A.property
  omega

theorem total (t : ℝ) : B.K + B.D + t • B.H = B.strict (divisor t) := by
  rw [B.decompose,K,D,H,sum_comm (s := (univ : Finset (Fin 4))),Finset.smul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  rw [ite_eq_left (all A),divisor,add_smul,add_smul,mul_smul,Finset.sum_smul]

def hyperplane := B.lines.pull (B.points.pull 1)

def pointSum := ∑ P, B.lines.pull (B.points.exceptional P)

def lineSum := ∑ L, B.lines.exceptional L

theorem global_formula (t : ℝ) :
    B.K + B.D + t • B.H =
      (-3+4*t) • B.hyperplane + (2-2*t) • B.pointSum + (1-t) • B.lineSum := by
  have h0 : divisor t infinity = -3+4*t := by simp [coefficient,infinity]
  have hP (P : Centers 2) : divisor t P.val - divisor t infinity = 2-2*t := by
    rw [h0,coefficient,P.property]
    push_cast
    ring
  have hL (L : Centers 1) : divisor t L.val - divisor t infinity = 1-t := by
    rw [h0,coefficient,L.property]
    push_cast
    ring
  rw [B.total,B.formula]
  simp only [hP,hL]
  rw [h0,map_add,map_sum,hyperplane,pointSum,lineSum,← map_smul,← map_smul,
      smul_eq_mul,mul_one,Finset.smul_sum,Finset.smul_sum]
  simp only [map_smul]

end Tower

theorem global_threshold {B : Tower E F} (G : Classes B) (t : ℝ) :
    B.K + B.D + t • B.H ∈
      closure (PointedCone.hull ℝ (Set.range B.prime ∪ Set.range G.horizontal) : Set F) ↔
      3/4 ≤ t := by
  rw [B.total]
  exact G.threshold t

end BoxMoments.Surface.Boundary
