module

public import BoxMoments.MapSpaces.Shared
public import BoxMoments.Relative.Orders
public import BoxMoments.Relative.Witness

/-!
# Clearing the witnesses on the original curve

Compute the allowance directly from the shared coefficient poles,
all site poles and the least finite witness orders. The nonzero row
condition implies existence of a nonzero witness over the function
field, including after reduction to positive characteristic.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces.Paths

open Poles Systems Deformations

variable {Z ι : Type*} [Fintype ι] {r : ℕ} {Λ : Finset (ι → ℕ)}
    {S : Source} {U : Original S Z ι r}

structure Active (U : Original S Z ι r) (a : Entries Λ → Z) : Prop where
  hz : (0 : ι → ℕ) ∈ Λ
  nonzero : ∀ j l, Cluster.value (U.z ∘ a) l (U.x j) ≠ 0

variable {a : Entries Λ → Z} (h : Active U a)

include h in
theorem detected (K : ℕ) (j : Fin r) :
    ∃ b ∈ Witness.tests Λ K, Cluster.params (U.z ∘ a) (U.x j) b ≠ 0 := by
  let l : Λ := ⟨0,h.hz⟩
  apply Relative.active h.hz (U.z ∘ a) (U.x j) K l
  rw [Relative.test_row]
  exact h.nonzero j l

variable (U a)

def poles (p : S.α) : ℕ :=
  (∑ v : Fin r × ι, U.H v.1 v.2 p) + ∑ l, U.B (a l) p

theorem site_le (p : S.α) (j i) : U.H j i p ≤ poles U a p :=
  (single_le_sum (f := fun v : Fin r × ι => U.H v.1 v.2 p)
    (fun _ _ => Nat.zero_le _) (mem_univ (j,i))).trans (Nat.le_add_right _ _)

theorem base_le (p : S.α) (l) : U.B (a l) p ≤ poles U a p :=
  (single_le_sum (f := fun v => U.B (a v) p)
    (fun _ _ => Nat.zero_le _) (mem_univ l)).trans (Nat.le_add_left _ _)

theorem bound (p : S.α) (j : Fin r) (v : Witness.Vars Λ) :
    ↑(-(poles U a p:ℤ)) ≤ (U.C.place p).v (Sum.elim (U.z ∘ a) (U.x j) v) := by
  rcases v with l|i
  · exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr (base_le U a p l))))
      ((bound_iff U.C _ _).mp (U.base (a l)) p)
  exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr (site_le U a p j i))))
    ((bound_iff U.C _ _).mp (U.bounded j i) p)

variable {U a} (K : ℕ)

def J (p : S.α) (j : Fin r) : ℤ :=
  Relative.least (U.C.place p) (detected h K j) +
    (Relative.degree (Witness.tests Λ K):ℤ) * poles U a p

theorem effective (p : S.α) (j : Fin r) : 0 ≤ J h K p j :=
  Relative.cleared (U.C.place p) (x := Sum.elim (U.z ∘ a) (U.x j))
    (detected h K j) (Int.natCast_nonneg _) (bound U a p j)

def allowance (p : S.α) : ℕ := poles U a p + ∑ j, (J h K p j).toNat

theorem poles_le (p : S.α) : poles U a p ≤ allowance h K p := Nat.le_add_right _ _

theorem witness (p : S.α) (j : Fin r) :
    ∃ b ∈ Witness.tests Λ K, Cluster.params (U.z ∘ a) (U.x j) b ≠ 0 ∧
      (U.C.place p).ord (Cluster.params (U.z ∘ a) (U.x j) b) ≤ allowance h K p := by
  obtain ⟨b,hb,hn,he⟩ := Relative.attained (U.C.place p) (detected h K j)
  have ht : (J h K p j).toNat ≤ allowance h K p :=
    (single_le_sum (f := fun i => (J h K p i).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _)
  have hl : Relative.least (U.C.place p) (detected h K j) ≤ J h K p j :=
    le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  exact ⟨b,hb,hn,he.le.trans (hl.trans (by omega))⟩

end BoxMoments.MapSpaces.Paths
