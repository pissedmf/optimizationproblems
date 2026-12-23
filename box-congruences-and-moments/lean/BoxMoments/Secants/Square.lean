module

public import BoxMoments.Secants.Sixth

/-!
# Square roots of a unit at the two odd prime powers
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {p r q n : ℕ} {x y : ZMod q}

theorem lift_unit {z : ZMod (p^n)} (hp : p.Prime) (hz : ¬ IsUnit z) : red p z = 0 := by
  let : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  by_contra h
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right n
  exact hz (by simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_iff_coprime z.val (p^n)).mpr hc)

theorem roots (hp : p.Prime) (ho : 2 < p) (hn : 0 < n)
    (x y : ZMod (p^n)) (hx : IsUnit x) (he : x^2 = y^2) :
    y = x ∨ y = -x := by
  let : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  have h : (x-y)*(x+y) = 0 := by linear_combination he
  by_cases hu : IsUnit (x-y)
  · exact Or.inr (eq_neg_of_add_eq_zero_right (hu.mul_right_inj.mp (h.trans (mul_zero _).symm)))
  by_cases hv : IsUnit (x+y)
  · exact Or.inl (sub_eq_zero.mp (hv.mul_left_inj.mp (h.trans (zero_mul _).symm))).symm
  have hr : p ∣ p^n := dvd_pow_self _ hn.ne'
  have hs := lift_unit hp hu
  have ht := lift_unit hp hv
  rw [red_eq hr,map_sub] at hs
  rw [red_eq hr,map_add] at ht
  have h₂ : IsUnit (2:ZMod p) := by
    have ha := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 2 from
      fun hd => ho.not_ge (Nat.le_of_dvd (by decide) hd))).symm
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 p).mpr ha
  have h₀ : (2:ZMod p) * (ZMod.castHom hr _ x) = 0 := by
    rw [two_mul]
    exact (congrArg (fun z => ZMod.castHom hr _ x + z) (sub_eq_zero.mp hs)).trans ht
  have : Nontrivial (ZMod p) := by let : Fact (1 < p) := ⟨hp.one_lt⟩; infer_instance
  exact False.elim ((h₂.mul (hx.map (ZMod.castHom hr _))).ne_zero h₀)

theorem project_roots [NeZero q] (hp : p.Prime) (ho : 2 < p) (hn : 0 < n) (hd : p^n ∣ q)
    (hx : IsUnit x) (he : x^2 = y^2) :
    red (p^n) y ∈ ({red (p^n) x,-red (p^n) x} : Finset _) := by
  rw [mem_insert,mem_singleton,red_eq hd,red_eq hd]
  exact roots hp ho hn _ _ (hx.map (ZMod.castHom hd _)) (by rw [← map_pow,← map_pow,he])

theorem glue [NeZero q] (h : q = p*r) (hc : p.Coprime r)
    (hp : red p x = red p y) (hr : red r x = red r y) : x = y := by
  have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val:ℤ) (y.val:ℤ) p).mp
    (by simpa only [red,Int.cast_natCast] using hp)
  have h₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val:ℤ) (y.val:ℤ) r).mp
    (by simpa only [red,Int.cast_natCast] using hr)
  have h₃ := hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂)
  rw [← h] at h₃
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (Int.natCast_dvd.mpr h₃)

end BoxMoments.Secants
