module

public import BoxMoments.Relative.Functions
public import BoxMoments.Relative.Orders
public import BoxMoments.Relative.Minima

/-!
# The allowance divisor in the path comparison

At a prime downstairs, clear every witness at site i by the same power
of an equation of S. Read the principalized ideal by its least order.
All sites use the same S, including the shared coefficient poles once.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative.Paths

open Asymptotic Geometry Systems Poles

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {B : Polarized G}

structure Orders (C : Coordinates B) where
  place : Fin B.n → Place ℚ G.FieldOf
  coordinate : ∀ i j, ↑(-(C.divisor j i)) ≤ (place i).v (G.read j)

namespace Orders

variable {C : Coordinates B} (R : Orders C)

def poles (C : Coordinates B) : Div B.n :=
  (∑ a : Fin r × ι, C.H a.1 a.2) + ∑ b : Entries Λ, C.Z (.inr b)

theorem nonnegative (C : Coordinates B) : 0 ≤ poles C :=
  add_nonneg (sum_nonneg fun _ _ => C.nonnegative _) (sum_nonneg fun _ _ => C.nonnegative _)

theorem bound (i : Fin B.n) (j : Fin r) (a : Witness.Vars Λ) :
    ↑(-(poles C i)) ≤ (R.place i).v (inputs G j a) := by
  have hs := sum_nonneg (s := univ) (f := fun a : Fin r × ι => C.H a.1 a.2)
    (fun _ _ => C.nonnegative _)
  have hc := sum_nonneg (s := univ) (f := fun b : Entries Λ => C.Z (.inr b))
    (fun _ _ => C.nonnegative _)
  rcases a with b|k
  · refine le_trans ?_ (R.coordinate i (.inl (.inr b)))
    rw [WithTop.coe_le_coe,neg_le_neg_iff]
    exact (show C.Z (.inr b) ≤ poles C from
      (single_le_sum (f := fun v : Entries Λ => C.Z (.inr v))
        (fun _ _ => C.nonnegative _) (mem_univ b)).trans (le_add_of_nonneg_left hs)) i
  refine le_trans ?_ (R.coordinate i (.inr (j,k)))
  rw [WithTop.coe_le_coe,neg_le_neg_iff]
  exact (show C.H j k ≤ poles C from
    (single_le_sum (f := fun v : Fin r × ι => C.H v.1 v.2)
      (fun _ _ => C.nonnegative _) (mem_univ (j,k))).trans (le_add_of_nonneg_right hc)) i

def J (K : ℕ) (j : Fin r) : Div B.n := fun i =>
  least (R.place i) (detected G j K) + (degree (Witness.tests Λ K) : ℤ) * poles C i

theorem effective (K : ℕ) (j : Fin r) : 0 ≤ R.J K j := by
  intro i
  exact cleared (R.place i) (x := inputs G j) (detected G j K)
    (nonnegative C i) (R.bound i j)

def A (K : ℕ) : Div B.n := poles C + ∑ j, R.J K j

theorem positive (K : ℕ) : 0 ≤ R.A K :=
  add_nonneg (nonnegative C) (sum_nonneg fun j _ => R.effective K j)

theorem witness (K : ℕ) (i : Fin B.n) (j : Fin r) :
    ∃ b ∈ Witness.tests Λ K, form G j b ≠ 0 ∧ (R.place i).ord (form G j b) ≤ R.A K i := by
  obtain ⟨b,hb,he,hv⟩ := attained (R.place i) (detected G j K)
  have hj : R.J K j ≤ R.A K :=
    (single_le_sum (f := R.J K) (fun l _ => R.effective K l)
      (mem_univ j)).trans (le_add_of_nonneg_left (nonnegative C))
  refine ⟨b,hb,he,hv.le.trans (le_trans ?_ (hj i))⟩
  exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) (nonnegative C i))

end Orders

end BoxMoments.Relative.Paths
