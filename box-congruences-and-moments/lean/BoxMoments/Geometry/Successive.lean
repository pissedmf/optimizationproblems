module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Successive poles and the degree budget

The input records what a moving component and a pole specialization
supply in Lemma 2.2. The proof tracks contact at each point of the
source curve, charges each escaping coordinate once, and terminates
within the original number of evaluation conditions.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Data of a source curve restricted to the finite contact divisor.
The order of a zero may be capped at the contact multiplicity. -/
structure Contacts (ι : Type*) where
  points : ℕ
  F : Fin points → ℕ
  Z : Finset ι → Fin points → ℕ
  h : ι → ℕ

namespace Contacts

variable (C : Contacts ι) (d : ι → ℕ)

def degree (J : Finset ι) := ∑ p, (C.F p - C.Z J p)

def cost (J : Finset ι) := ∑ j ∈ J, d j * C.h j

/-- At a pole, u is the order of the leading function plus its pole
allowance at p. Only the contact places are summed here. -/
def loss (A : Finset ι) (u : ι → Fin C.points → ℕ) (p : Fin C.points) :=
  ∑ j ∈ A, d j * u j p

def residual (f : Fin C.points → ℕ) (A : Finset ι) (u : ι → Fin C.points → ℕ)
    (p : Fin C.points) := f p - C.loss d A u p

/-- A moving family (move) yields a nonempty escaping block and a
specialized point (site) with the retained evaluations. Unless the
original remaining tuple already has the required contacts, dropping
one evaluation supplies the next moving family. -/
structure Motion where
  move : ℕ → Finset ι → (Fin C.points → ℕ) → Prop
  site : ℕ → Finset ι → (Fin C.points → ℕ) → Prop
  start : move (Fintype.card ι) ∅ C.F
  pole : ∀ b J f, move b J f → ∃ A : Finset ι, A.Nonempty ∧ Disjoint J A ∧
    ∃ u : ι → Fin C.points → ℕ, (∀ j ∈ A, ∑ p, u j p ≤ C.h j) ∧
      site b (J ∪ A) (C.residual d f A u)
  drop : ∀ b J f, site b J f → (¬∀ p, f p ≤ C.Z J p) → J ≠ univ → 0 < b → move (b-1) J f
  empty : ∀ b f, site b univ f → ∀ p, f p ≤ C.Z univ p

omit [Fintype ι] [DecidableEq ι] in
theorem total (A : Finset ι) (u : ι → Fin C.points → ℕ)
    (h : ∀ j ∈ A, ∑ p, u j p ≤ C.h j) :
    ∑ p, C.loss d A u p ≤ C.cost d A := by
  unfold loss cost
  rw [sum_comm]
  exact sum_le_sum fun j hj => by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (h j hj)

omit [Fintype ι] in
theorem update {J A : Finset ι} (ha : Disjoint J A)
    (u : ι → Fin C.points → ℕ) (hu : ∀ j ∈ A, ∑ p, u j p ≤ C.h j)
    (f : Fin C.points → ℕ) (hf : ∑ p, (C.F p - f p) ≤ C.cost d J) :
    ∑ p, (C.F p - C.residual d f A u p) ≤ C.cost d (J ∪ A) := by
  have h : ∑ p, (C.F p - C.residual d f A u p) ≤ ∑ p, ((C.F p - f p) + C.loss d A u p) :=
    sum_le_sum fun p _ => by unfold residual; omega
  rw [sum_add_distrib] at h
  rw [cost,sum_union ha]
  exact h.trans (Nat.add_le_add hf (C.total d A u hu))

variable {C d}

theorem Motion.escape (G : C.Motion d) {b : ℕ} {J : Finset ι} {f : Fin C.points → ℕ}
    (hm : G.move b J f) (hb : Fintype.card ι ≤ b + J.card)
    (hf : ∑ p, (C.F p - f p) ≤ C.cost d J) :
    ∃ K : Finset ι, K.Nonempty ∧ C.degree K ≤ C.cost d K := by
  induction b using Nat.strong_induction_on generalizing J f with
  | ind b ih =>
    obtain ⟨A,ha,hd,u,hu,hs⟩ := G.pole b J f hm
    have hh := C.update d hd u hu f hf
    have hk := card_union_of_disjoint hd
    have hp := ha.card_pos
    have he := card_le_univ (J ∪ A)
    have hb' : 0 < b := by omega
    by_cases hz : ∀ p, C.residual d f A u p ≤ C.Z (J ∪ A) p
    · refine ⟨J ∪ A,ha.mono subset_union_right,?_⟩
      exact le_trans (sum_le_sum fun p _ => Nat.sub_le_sub_left (hz p) _) hh
    have hn : J ∪ A ≠ univ := by
      intro h
      rw [h] at hs hz
      exact hz (G.empty _ _ hs)
    exact ih (b-1) (by omega) (G.drop _ _ _ hs hz hn hb') (by omega) hh

theorem Motion.finish (G : C.Motion d) :
    ∃ K : Finset ι, K.Nonempty ∧ C.degree K ≤ C.cost d K :=
  G.escape G.start (by simp) (by simp [cost])

end Contacts

end BoxMoments.Geometry
