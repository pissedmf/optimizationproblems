module

public import BoxMoments.Patches.Interpolation

/-!
# A finite cover at a prime

If more than d nodes were separated for a degree at most d test, choose
one minimizing its product of distances, then its nearest neighbour.
Interpolation on their disc gives a contradiction. This gives the same
partition cost as grouping by a closest algebraic root.
-/

@[expose] public section

noncomputable section

open Finset Polynomial IsAbsoluteValue

namespace BoxMoments.Patch

def distAt (p : ℕ) (x y : ℤ) := padicNorm p ((x : ℚ)-y)

/-- All translated rescalings in the disc satisfy the coefficient bound. -/
def Joined (p : ℕ) (P : ℚ[X]) (B : ℚ) (x y : ℤ) : Prop :=
  ∀ a : ℤ, distAt p a x ≤ distAt p x y →
    ∀ r : ℤ, padicNorm p r ≤ distAt p x y →
      Bounded (padicNorm p) (P.comp (affine a r)) B

variable {p d : ℕ} [Fact p.Prime] {P : ℚ[X]} {B : ℚ} {x y z : ℤ} {s : Finset ℤ}

theorem distAt_symm (p : ℕ) [Fact p.Prime] (x y : ℤ) : distAt p x y = distAt p y x :=
  abv_sub (padicNorm p) _ _

theorem triangle (p : ℕ) [Fact p.Prime] (x y z : ℤ) :
    distAt p x z ≤ max (distAt p x y) (distAt p y z) := by
  unfold distAt
  rw [← sub_add_sub_cancel (x : ℚ) (y : ℚ) (z : ℚ)]
  exact padicNorm.nonarchimedean

theorem Joined.symm (h : Joined p P B x y) : Joined p P B y x := by
  intro a ha r hr
  exact h a ((triangle p a y x).trans ((max_le ha le_rfl).trans (distAt_symm p y x).le))
    r (hr.trans (distAt_symm p y x).le)

theorem Joined.trans (h : Joined p P B x y) (h' : Joined p P B y z) : Joined p P B x z := by
  intro a ha r hr
  have ht := triangle p x y z
  rcases le_total (distAt p x y) (distAt p y z) with hle | hle
  · rw [max_eq_right hle] at ht
    exact h' a ((triangle p a x y).trans (max_le (ha.trans ht) hle)) r (hr.trans ht)
  · rw [max_eq_left hle] at ht
    exact h a (ha.trans ht) r (hr.trans ht)

theorem join_two (hd : 0 < d) (hP : P.natDegree ≤ d)
    (hv : ∀ i ∈ s, padicNorm p (P.eval i) ≤ B) (hs : d < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Joined p P B x y := by
  have hs' : s.Nonempty := card_pos.mp (hd.trans hs)
  obtain ⟨x,hx,hm⟩ := s.exists_min_image (distances (padicNorm p) s) hs'
  have he : (s.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy,hn⟩ := (s.erase x).exists_min_image (distAt p x) he
  refine ⟨x,hx,y,mem_of_mem_erase hy,(mem_erase.mp hy).1.symm,?_⟩
  intro a ha r hr
  have ha' (j : ℤ) (_ : j ∈ s) : padicNorm p ((a : ℚ)-j) ≤
      majorant (padicNorm p) x (distAt p x y) j :=
    (triangle p a x j).trans (max_le_max ha le_rfl)
  simpa only [one_pow,one_mul,mul_one] using
    interpolate_bound (local_addition p) hx hm hn ha' hr (hP.trans_lt hs) hv

theorem separated_small (hd : 0 < d) (hP : P.natDegree ≤ d)
    (hv : ∀ i ∈ s, padicNorm p (P.eval i) ≤ B)
    (h : (s : Set ℤ).Pairwise (fun x y => ¬Joined p P B x y)) : s.card ≤ d := by
  by_contra! hs
  obtain ⟨x,hx,y,hy,hne,hj⟩ := join_two hd hP hv hs
  exact h hx hy hne hj

end BoxMoments.Patch
