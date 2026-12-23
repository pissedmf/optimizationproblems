module

public import BoxMoments.Widths.Arcs

/-!
# The signed target has order at least half the modulus
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Widths

variable {q : ℕ} [NeZero q] {t : ZMod q}

theorem adequate (ho : ∀ p : Primes q, p.val ≠ 2 → proj p t ≠ 0)
    (h₂ : ∀ h : 4 ∣ q, ZMod.castHom h (ZMod 4) t ≠ 0) : q ≤ 2 * addOrderOf t := by
  have hd : q.gcd t.val ∣ 2 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp ha
    rcases a with _|a
    · simp
    have hm := (dvd_pow_self p (Nat.succ_ne_zero a)).trans ha
    have hq := hm.trans (Nat.gcd_dvd_left _ _)
    by_cases he : p = 2
    · subst p
      rcases a with _|a
      · simp
      have h4 : 4 ∣ q.gcd t.val := (Nat.pow_dvd_pow 2 (show 2 ≤ a+1+1 by omega)).trans ha
      exfalso
      apply h₂ (h4.trans (Nat.gcd_dvd_left _ _))
      rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
      exact h4.trans (Nat.gcd_dvd_right _ _)
    · exfalso
      apply ho ⟨p,hp.mem_primeFactors' hq⟩ he
      rw [proj,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
      exact hm.trans (Nat.gcd_dvd_right _ _)
  rw [conductor]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left q t.val)).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) hd))

theorem adequate_one {x y z : ZMod q} {k : Dilations q} (hu : IsUnit x)
    (hx : k ∈ keep x) (hy : mark k y = mark k z) :
    q ≤ 2 * addOrderOf (x+y-z) := by
  apply adequate (one_away hx hy)
  intro h
  rw [map_sub,map_add,same_four hy h,add_sub_cancel_right]
  intro hz
  have h1 : (1:ZMod 4) = 0 := (hu.map (ZMod.castHom h (ZMod 4))).mul_right_cancel
    (by rw [one_mul,zero_mul,hz])
  exact (by decide : (1:ZMod 4) ≠ 0) h1

theorem adequate_two {x u y z : ZMod q} {k : Dilations q} (hx : IsUnit x)
    (hk : k ∈ keep (x+x)) (hu : mark k u = mark k x) (hy : mark k y = mark k z) :
    q ≤ 2 * addOrderOf (x+u+y-z) := by
  apply adequate (two_away hk hu hy)
  intro h
  rw [map_sub,map_add,map_add,same_four hy h,same_four hu h,add_sub_cancel_right,← two_mul]
  exact (hx.map _).mul_left_eq_zero.not.mpr (by decide)

end BoxMoments.Widths
