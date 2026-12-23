module

public import BoxMoments.Pairing.Divisor

/-!
# When one common divisor is already as large as a side length
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q H K : ℕ} [NeZero q] {c d : ZMod q} {A : ℝ}

theorem BoxBound.swap (h : BoxBound c d H K A) : BoxBound d c K H A := by
  intro a b s hs t ht w v
  have hh := h b a t ht s hs v w
  rw [moment,mul_comm (mass t v)] at hh
  simpa only [moment,mul_comm] using hh

theorem interval_eq {a x y : ℤ} {r : ℕ} (hr : H ≤ r)
    (hx : x ∈ interval a H) (hy : y ∈ interval a H) (hd : (r : ℤ) ∣ y-x) : x = y := by
  rw [mem_interval] at hx hy
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem Full.other_unit (h : Full c d) : IsUnit (red (depth d) c) := by
  rw [red,ZMod.isUnit_iff_coprime]
  by_contra hc
  obtain ⟨p,hp,hpc,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h.no_common hp.one_lt (hpd.trans (depth_dvd d))
    ((ZMod.natCast_eq_zero_iff _ _).mpr hpc) (red_zero hpd)

theorem injective_target (hf : Full c d) (hg : H ≤ depth d) (hk : K ≤ addOrderOf d)
    {a b : ℤ} {x x' y y' : ℤ}
    (hx : x ∈ units q a H) (hx' : x' ∈ units q a H)
    (hy : y ∈ units q b K) (hy' : y' ∈ units q b K)
    (he : reciprocal c x + reciprocal d y = reciprocal c x' + reciprocal d y') :
    x = x' ∧ y = y' := by
  obtain ⟨hx,ux⟩ := mem_units.mp hx
  obtain ⟨hx',ux'⟩ := mem_units.mp hx'
  obtain ⟨hy,uy⟩ := mem_units.mp hy
  obtain ⟨hy',uy'⟩ := mem_units.mp hy'
  have hd := depth_dvd d
  have hz (z : ℤ) (hu : IsUnit (z : ZMod q)) : red (depth d) (reciprocal d z) = 0 := by
    rw [red_reciprocal hd d hu,reciprocal,red_zero (dvd_refl _),zero_mul]
  have hh := congrArg (ZMod.castHom hd (ZMod (depth d))) he
  rw [map_add,map_add] at hh
  simp only [← red_eq hd,hz _ uy,hz _ uy',add_zero] at hh
  have hxx := interval_eq hg hx hx' ((input_label hd hf.other_unit ux ux').mp hh)
  subst x'
  exact ⟨rfl,interval_eq hk hy hy' ((reciprocal_eq_iff _ uy uy').mp (add_left_cancel he))⟩

theorem wide_gcd (hf : Full c d) (hg : H ≤ depth d) (hk : K ≤ addOrderOf d) :
    BoxBound c d H K 1 := by
  intro a b s hs t ht w v
  rw [moment_eq,← pair_mass]
  apply profile_bound
  intro u
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,he'⟩ := mem_filter.mp hy
  obtain ⟨hx,htx⟩ := mem_product.mp hx
  obtain ⟨hy,hty⟩ := mem_product.mp hy
  obtain ⟨h₁,h₂⟩ := injective_target hf hg hk (hs hx) (hs hy) (ht htx) (ht hty) (he.trans he'.symm)
  exact Prod.ext h₁ h₂

end BoxMoments.Pairing
