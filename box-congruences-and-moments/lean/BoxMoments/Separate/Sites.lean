module

public import BoxMoments.Separate.Loss

/-!
# From the joint conductor to local exponents

The coefficient exponents are capped at the modulus exponent. At most
one is positive, and whenever either is positive the target is a unit.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Pairing.Local

variable {q p i a : ℕ} [NeZero q] {c d : ZMod q} {z : ℤ × ℤ}

theorem depth_neg (d : ZMod q) : depth (-d) = depth d := by
  have h := addOrderOf_neg d
  rw [conductor,conductor,← depth,← depth] at h
  simpa only [Nat.div_div_self (depth_dvd _) (NeZero.ne q)] using congrArg (q / ·) h

theorem capped (hp : p.Prime) (x : ℤ) :
    Capped p (ord p q) (ord p (part q x)) x := by
  have h := ord_le p (part_dvd q x) (NeZero.pos q)
  refine ⟨h,h.eq_or_lt.elim (fun he => Or.inr ⟨he,?_⟩) (fun hl => Or.inl
    ⟨hl,exact_part hp (NeZero.pos q) hl⟩)⟩
  rw [← he]
  exact (ord_dvd p (part q x)).trans (Int.natCast_dvd.mpr (part_dvd_abs _ _))

theorem capped_coeff (hp : p.Prime) (c : ZMod q) :
    Capped p (ord p q) (ord p (depth c)) (c.val:ℤ) := by
  simpa only [part,Int.natAbs_natCast,depth] using (capped (q := q) hp (c.val:ℤ))

theorem Capped.product {x y : ℤ} (h : Capped p a i x) (hp : p.Prime) (hy : Regular p y) :
    Capped p a i (x*y) := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨hi,hx⟩|⟨hi,hx⟩
  · have he : Exact p 0 y := ⟨by simp,by simpa [Regular] using hy⟩
    exact Or.inl ⟨hi,by simpa using (exact_mul hp hx he).1⟩
  · exact Or.inr ⟨hi,dvd_mul_of_dvd_left hx _⟩

theorem Capped.exact_zero {x : ℤ} (h : Capped p a i x) (ha : 0 < a) (hi : i = 0) :
    Exact p 0 x := by
  rcases h.2 with ⟨_,hx⟩|⟨he,_⟩
  · exact hi ▸ hx
  omega

omit [NeZero q] in
theorem ord_zero (c : ZMod q) (h : Regular p c.val) : ord p (depth c) = 0 := by
  by_contra he
  have hh := Nat.dvd_of_factorization_pos (show (depth c).factorization p ≠ 0 from he)
  exact h (by exact_mod_cast hh.trans (Nat.gcd_dvd_right _ _))

theorem disjoint (hf : Full c d) (hp : p.Prime) (hq : p ∣ q) :
    ord p (depth c) = 0 ∨ ord p (depth d) = 0 := by
  by_contra! h
  exact hf.no_common hp.one_lt hq
    (red_zero (Nat.dvd_of_factorization_pos h.1)) (red_zero (Nat.dvd_of_factorization_pos h.2))

theorem coefficient_budget (hf : Full c d) (hp : p.Prime) (hq : p ∣ q) :
    ord p (depth c) + ord p (depth d) ≤ ord p q := by
  have hc := ord_le p (depth_dvd c) (NeZero.pos q)
  have hd := ord_le p (depth_dvd d) (NeZero.pos q)
  rcases disjoint hf hp hq with h|h <;> omega

theorem target_unit (hf : Full c d) (hp : p.Prime)
    (hx : IsUnit (z.1 : ZMod q)) (hy : IsUnit (z.2 : ZMod q))
    (h : ord p (depth c) + ord p (depth d) ≠ 0) :
    ord p (depth (phase c d z)) = 0 := by
  by_contra hn
  have hh : 0 < ord p (depth (phase c d z)) := Nat.pos_of_ne_zero hn
  obtain ⟨uc,ud⟩ := (hf.reciprocal hx hy).units (dvd_refl _)
  have hd := depth_dvd (phase c d z)
  exact h (by rw [ord_zero c (regular_coeff hp hh (coefficient_unit hd hx uc)),
    ord_zero d (regular_coeff hp hh (coefficient_unit hd hy ud))])

end BoxMoments.Separate
