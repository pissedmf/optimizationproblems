module

public import BoxMoments.Widths.Sound

/-!
# Combining the tests at a full target

Record only one failing subset and its order. The unused value of the
code denotes the tuples on which all proper tests pass.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] {B K ε : ℝ}

abbrev Tag (ι : Type*) (q : ℕ) := Option (Finset ι × ↥q.divisors)

def Fits (f : ι → Input q) (x : ι → ℤ) : Tag ι q → Prop
  | none => Pass f x
  | some (J,d) => J.Nonempty ∧ J ≠ univ ∧ (d.val : ℝ) ≤ widths f J ∧
    addOrderOf (subtotal f J x) ∣ d.val

omit [DecidableEq ι] in
theorem tag_exists (f : ι → Input q) (x : ι → ℤ) : ∃ t, Fits f x t := by
  by_cases hp : Pass f x
  · exact ⟨none,hp⟩
  unfold Pass at hp
  push Not at hp
  obtain ⟨J,hj,hj',hd⟩ := hp
  let d := addOrderOf (subtotal f J x)
  have hm : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨conductor_dvd _,NeZero.ne _⟩
  exact ⟨some (J,⟨d,hm⟩),hj,hj',hd.le,dvd_refl d⟩

theorem tag_bound (h : Leading.Tiled (fun _ : ι => 1) 2 ε K) (hq : 1 < q)
    (f : ι → Input q) (hf : Full f) (hp : Proper f ε B) {E : Finset (ι → ℤ)}
    (he : E ⊆ box fun i => (f i).s) (hn : E.Nonempty)
    (a : Tag ι q) (ha : ∀ x ∈ E, Fits f x a) :
    regionMass f E ≤ bound f univ ε (max K (B^2)) := by
  rcases a with _|⟨J,d⟩
  · exact (pass_bound h hq f hf he ha).trans (bound_mono (le_max_left _ _) _ _ _)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hj,hj',hd,_⟩ := ha x hx
  exact (bad_estimate f J hj hj' hp he (Nat.mem_divisors.mp d.property).1 hd
    (fun x hx => (ha x hx).2.2.2)).trans (bound_mono (le_max_right _ _) _ _ _)

def count (ι : Type*) [Fintype ι] (q : ℕ) : ℝ :=
  ((2:ℝ)^Fintype.card ι * q.divisors.card + 1)^2

theorem full_bound (h : Leading.Tiled (fun _ : ι => 1) 2 ε K) (hq : 1 < q)
    (f : ι → Input q) (hf : Full f) (hp : Proper f ε B) :
    moment f univ ≤ count ι q * bound f univ ε (max K (B^2)) := by
  choose a ha using tag_exists f
  have hc : count ι q = (((univ : Finset (Tag ι q)).card : ℝ))^2 := by
    simp [count,Tag]
  let z := subtotal f univ
  let E := box fun i => (f i).s
  let w := tensor fun i => (f i).w
  rw [moment_all,mixed_profile,hc]
  have hm : mass univ (profile E z w) ≤ regionMass f E := sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (profile_le_absolute _ _ _ _) _
  refine hm.trans (sum_profile_mass _ _ a univ (fun _ _ => mem_univ _)
    (bound_nonneg _ _ (le_max_of_le_left h.nonneg) _) ?_)
  intro t _ hn
  refine tag_bound h hq f hf hp (filter_subset _ _) hn t ?_
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact ha x

end BoxMoments.Widths
