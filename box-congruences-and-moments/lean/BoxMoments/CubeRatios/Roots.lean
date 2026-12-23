module

public import BoxMoments.CubeRatios.Values
public import BoxMoments.Secants.Square

/-!
# Passing from rational squares to tags modulo the prime square

Keeping the square of the rational quotient avoids deciding the
sign of an integer leading coefficient.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Finset

variable {p : ℕ} {a b z w : ZMod (p^2)} {x y u v : ℤ} {q : ℚ}

def key (x y : ℤ) := ((y:ℚ)/(x:ℚ))^2

structure Law (a b z : ZMod (p^2)) (x y : ℤ) : Prop where
  factor : IsUnit a
  unit : IsUnit z
  left : IsUnit (x:ZMod (p^2))
  equation : a*z^2*x = b*y

theorem key_cross (hx : x ≠ 0) (hu : u ≠ 0) (he : key x y = key u v) :
    y^2*u^2 = v^2*x^2 := by
  rw [key,key,div_pow,div_pow] at he
  exact_mod_cast (div_eq_div_iff (pow_ne_zero 2 (Int.cast_ne_zero (α := ℚ) |>.mpr hx))
    (pow_ne_zero 2 (Int.cast_ne_zero (α := ℚ) |>.mpr hu))).mp he

theorem Law.fourth (hp : p.Prime) (h : Law a b z x y) (g : Law a b w u v)
    (he : key x y = key u v) : (z^2)^2 = (w^2)^2 := by
  have : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  have hx : x ≠ 0 := by intro hn; exact h.left.ne_zero (by rw [hn,Int.cast_zero])
  have hu : u ≠ 0 := by intro hn; exact g.left.ne_zero (by rw [hn,Int.cast_zero])
  have hh := congrArg (fun n : ℤ => (n:ZMod (p^2))) (key_cross hx hu he)
  simp only [Int.cast_mul,Int.cast_pow] at hh
  have hz := congrArg (fun r => r^2) h.equation
  have hw := congrArg (fun r => r^2) g.equation
  apply (((h.factor.mul h.left).mul g.left).pow 2).mul_left_cancel
  linear_combination (u:ZMod (p^2))^2*hz - (x:ZMod (p^2))^2*hw + b^2*hh

variable [NeZero p]

def possible (a b : ZMod (p^2)) (q : ℚ) : Finset (ZMod (p^2)) := by
  classical
  exact univ.filter fun z => ∃ x y : ℤ, key x y = q ∧ Law a b z x y

theorem mem_possible (h : Law a b z x y) : z ∈ possible a b (key x y) := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,x,y,rfl,h⟩

omit [NeZero p] in
theorem two (hp : p.Prime) (ho : 2 < p) {U : Finset (ZMod (p^2))}
    (h : ∀ z ∈ U, IsUnit z) (he : ∀ z ∈ U, ∀ w ∈ U, z^2 = w^2) : U.card ≤ 2 := by
  rcases U.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp
  have hs : U ⊆ {z,-z} := by
    intro w hw
    rw [mem_insert,mem_singleton]
    exact Secants.roots hp ho (by decide) z w (h z hz) (he z hz w hw)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

theorem possible_card (hp : p.Prime) (ho : 2 < p) : (possible a b q).card ≤ 4 := by
  classical
  let U := possible a b q
  have hv (z : ZMod (p^2)) (hz : z ∈ U) : ∃ x y : ℤ, key x y = q ∧ Law a b z x y :=
    (mem_filter.mp hz).2
  have hu (z : ZMod (p^2)) (hz : z ∈ U) : IsUnit z := by
    obtain ⟨_,_,_,h⟩ := hv _ hz
    exact h.unit
  let f := fun z : ZMod (p^2) => z^2
  have hm : (U.image f).card ≤ 2 := by
    apply two hp ho
    · intro _ hz'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
      exact (hu z hz).pow _
    intro _ hz' _ hw'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hw'
    obtain ⟨_,_,he,h⟩ := hv z hz
    obtain ⟨_,_,he',h'⟩ := hv w hw
    exact h.fourth hp h' (he.trans he'.symm)
  change U.card ≤ 4
  rw [card_eq_sum_card_image f U]
  apply le_trans (b := ∑ _ ∈ U.image f, 2)
  · refine sum_le_sum fun y _ => two hp ho
      (fun z hz => hu z (mem_filter.mp hz).1) ?_
    exact fun _ hz _ hw => (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  rw [sum_const,smul_eq_mul]
  omega

end BoxMoments.CubeRatios
