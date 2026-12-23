module

public import BoxMoments.Pairing.Short

/-!
# Restricting to a divisor of the joint conductor
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q r H K : ℕ} [NeZero q] {c d : ZMod q} {A : ℝ}

theorem Full.coprime (h : Full c d) : (depth c).Coprime (depth d) := by
  by_contra hh
  obtain ⟨p,hp,hpc,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact h.no_common hp.one_lt (hpc.trans (depth_dvd c)) (red_zero hpc) (red_zero hpd)

theorem of_coprime (h : (depth c).Coprime (depth d)) : Full c d := by
  have hd := Nat.lcm_dvd (conductor_dvd c) (conductor_dvd d)
  apply Nat.eq_of_dvd_of_div_eq_one hd
  have hc := Nat.dvd_gcd (Nat.div_dvd_of_dvd hd)
    ((order_dvd_iff_val hd c).mp (Nat.dvd_lcm_left _ _))
  have he := Nat.dvd_gcd (Nat.div_dvd_of_dvd hd)
    ((order_dvd_iff_val hd d).mp (Nat.dvd_lcm_right _ _))
  exact Nat.dvd_one.mp (h.gcd_eq_one ▸ (show q / _ ∣ Nat.gcd (depth c) (depth d)
    from Nat.dvd_gcd hc he))

omit [NeZero q] in
theorem depth_red (hr : r ∣ q) (c : ZMod q) : depth (red r c) ∣ depth c := by
  have hd := depth_dvd (red r c)
  refine Nat.dvd_gcd (hd.trans hr) ((Nat.dvd_mod_iff hd).mp ?_)
  rw [← ZMod.val_natCast]
  exact Nat.gcd_dvd_right _ _

variable [NeZero r]

theorem Full.reduce (h : Full c d) (hr : r ∣ q) : Full (red r c) (red r d) :=
  of_coprime (h.coprime.of_dvd (depth_red hr c) (depth_red hr d))

theorem order_red (hr : r ∣ q) (hc : depth c ≤ K) (hm : H*K ≤ r) :
    H ≤ addOrderOf (red r c) := by
  rw [conductor]
  apply (Nat.le_div_iff_mul_le (depth_pos (red r c))).mpr
  exact (Nat.mul_le_mul_left H ((Nat.le_of_dvd (depth_pos c) (depth_red hr c)).trans hc)).trans hm

omit [NeZero q] [NeZero r] in
theorem units_project (hr : r ∣ q) (a : ℤ) (H : ℕ) : units q a H ⊆ units r a H := by
  intro x hx
  exact mem_units.mpr ⟨(mem_units.mp hx).1, red_input hr (mem_units.mp hx).2⟩

theorem BoxBound.project (hr : r ∣ q) (h : BoxBound (red r c) (red r d) H K A) :
    BoxBound c d H K A := by
  intro a b s hs t ht w v
  have hh := h a b s (hs.trans (units_project hr _ _)) t (ht.trans (units_project hr _ _))
    (absolute w) (absolute v)
  rw [mass_absolute,mass_absolute] at hh
  refine le_trans (moment_reduction _ _ _ _ _ _ ?_) hh
  intro x hx y hy he
  have hmap (z : ℤ × ℤ) (hz : z ∈ s ×ˢ t) :
      target (reciprocal (red r c)) (reciprocal (red r d)) z =
        ZMod.castHom hr (ZMod r) (target (reciprocal c) (reciprocal d) z) := by
    obtain ⟨hz,ht'⟩ := mem_product.mp hz
    rw [target,target,map_add,red_eq hr,red_eq hr,
      reduce_reciprocal hr c (mem_units.mp (hs hz)).2,
      reduce_reciprocal hr d (mem_units.mp (ht ht')).2]
  rw [hmap _ hx,hmap _ hy,he]

end BoxMoments.Pairing
