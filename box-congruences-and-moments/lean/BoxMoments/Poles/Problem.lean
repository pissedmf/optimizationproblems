module

public import BoxMoments.Poles.Divisor
public import BoxMoments.Poles.Boundary
public import BoxMoments.Poles.Schedule
public import BoxMoments.Geometry.Successive

/-!
# The successive-pole problem in coordinates

All contact multiplicities and degrees are computed in the function
field. A subspace of the complete linear series suffices. The entries
in each basis are independent and satisfy the given pole bounds.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles

open Geometry

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F]

structure Problem (k F α : Type*) [Field k] [Field F] [Algebra k F]
    {ι : Type*} (d : ι → ℕ) where
  C : Curve k F α
  s : ℕ
  q : Fin s ↪ α
  m : Fin s → ℕ
  B : ι → α →₀ ℕ
  n : ι → ℕ
  b : BasisData n F
  independent : ∀ (x : Vector n k) i, x i ≠ 0 → value b x i ≠ 0
  bounded : ∀ (x : Vector n k) i, C.bounded (B i) (value b x i)
  c : Coeff ι F
  initial : Vector n k

namespace Problem

variable [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (D : Problem k F α d)

def eval (J : Finset ι) (x : Vector D.n k) := Grid.top d D.c J (value D.b x)

def contact (J : Finset ι) (f : Fin D.s → ℕ) (x : Vector D.n k) :=
  ∀ p, D.eval J x ∈ (D.C.place (D.q p)).vanish (f p)

def data : Contacts ι where
  points := D.s
  F := D.m
  Z J p := (D.C.place (D.q p)).cap (D.m p) (D.eval J D.initial)
  h i := Curve.degree (D.B i)

theorem original {J : Finset ι} {f : Fin D.s → ℕ} (hf : f ≤ D.m) :
    (∀ p, f p ≤ D.data.Z J p) ↔ D.contact J f D.initial :=
  forall_congr' fun p => Place.cap_iff _ (hf p)

def locus (J : Finset ι) (f : Fin D.s → ℕ) : Set (Vector D.n k) :=
  {x | (∀ i ∈ J, x i = D.initial i) ∧ D.contact J f x}

def solutions : Set (Vector D.n k) := {x | D.contact ∅ D.m x}

theorem first : D.locus ∅ D.m = D.solutions := by
  ext x
  simp [locus,solutions]

abbrev Labels := Finset ι × (∀ p, Fin (D.m p + 1))

def family (j : D.Labels) := D.locus j.1 (fun p => (j.2 p).val)

theorem choose [Infinite k] (a : ℕ) :
    ∃ w : ℕ → Vector D.n k, ∀ b < a, ∀ J f, f ≤ D.m →
      (slice D.initial w b (D.locus J f)).Finite →
      ∀ x ∈ slice D.initial w (b+1) (D.locus J f), x = D.initial := by
  obtain ⟨w,hw⟩ := schedule D.initial D.family a
  refine ⟨w,fun b hb J f hf => ?_⟩
  exact hw b hb (J,fun p => ⟨f p,Nat.lt_succ_of_le (hf p)⟩)

end Problem

end BoxMoments.Poles
