module

public import BoxMoments.LocalHeights.Arithmetic

/-!
# Finite families of divisors and the height machine

Restrict to finitely many prime divisors disjoint from the chosen open.
A frame at each rational point of the open can represent a metrized
divisor. We use the usual tensor, dual, change-of-metric and canonical
section rules for *arbitrary* such divisors. The hypotheses contain no
order comparisons specific to a birational construction.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Birational

open Sections LocalHeights

variable {Ω I J : Type*}

structure Section (Ω : Type*) where
  norm : ℕ → Ω → ℝ
  effective : Metrics.Effective norm

def Section.frame (S : Section Ω) := ofEffective S.effective

structure Theory (Ω I : Type*) where
  represents : (I → ℤ) → (Ω → Frame) → Prop
  trivial : represents 0 0
  tensor : ∀ {a b f g}, represents a f → represents b g → represents (a+b) (f+g)
  dual : ∀ {a f}, represents a f → represents (-a) (-f)
  compare : ∀ {a f g}, represents a f → represents a g → Equivalent f g
  choose : ∀ a : I → ℤ, 0 ≤ a → Section Ω
  canonical : ∀ a ha, represents a (choose a ha).frame

namespace Theory

variable (T : Theory Ω I) {a b : I → ℤ} {f g : Ω → Frame}

theorem sum [Fintype J] (d : J → I → ℤ) (s : J → Ω → Frame)
    (h : ∀ j, T.represents (d j) (s j)) : T.represents (∑ j, d j) (∑ j, s j) := by
  classical
  suffices H : ∀ t : Finset J, T.represents (∑ j ∈ t, d j) (∑ j ∈ t, s j) from H univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using T.trivial
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi]; exact T.tensor (h i) ih

theorem power (h : T.represents a f) (n : ℕ) :
    T.represents (n • a) (fun z => (n:ℝ) • f z) := by
  have he : (fun z => (n:ℝ) • f z) = n • f := by
    funext z
    exact Nat.cast_smul_eq_nsmul ℝ n (f z)
  rw [he]
  clear he
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact T.trivial
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact T.tensor ih h

def below (hf : T.represents a f) (hg : T.represents b g) (h : a ≤ b) : Below f g := by
  let M := T.choose (b-a) (sub_nonneg.mpr h)
  refine ⟨M.norm,M.effective,?_⟩
  have H : T.represents (a + (b-a)) (f + M.frame) := T.tensor hf (T.canonical _ _)
  rw [add_sub_cancel] at H
  exact T.compare H hg

end Theory

end BoxMoments.Birational
