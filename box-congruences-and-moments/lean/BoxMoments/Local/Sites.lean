module

public import BoxMoments.Local.Levels

/-!
# Exact leading and target orders at an active prime
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {q p i s h : ℕ} {c d : ZMod q} {z w : ℤ × ℤ} {x : ℤ}

theorem ord_dvd (p q : ℕ) : (p : ℤ)^ord p q ∣ (q : ℤ) := by
  rw [← Int.natCast_pow,Int.natCast_dvd_natCast]
  exact Nat.ordProj_dvd q p

theorem exact_ord (hp : p.Prime) (hi : 0 < i) : Exact p (ord p i) (i : ℤ) := by
  refine ⟨ord_dvd _ _,?_⟩
  rw [← Int.natCast_pow,Int.natCast_dvd_natCast,hp.pow_dvd_iff_le_factorization hi.ne',ord]
  omega

theorem exact_part (hp : p.Prime) (hq : 0 < q) (hx : ord p (part q x) < ord p q) :
    Exact p (ord p (part q x)) x := by
  have he := exact_ord hp (Nat.pos_of_dvd_of_pos (part_dvd q x) hq)
  refine ⟨he.1.trans (Int.natCast_dvd.mpr (part_dvd_abs _ _)),?_⟩
  intro hd
  rw [← Int.natCast_pow,Int.natCast_dvd] at hd
  apply he.2
  rw [← Int.natCast_pow,Int.natCast_dvd_natCast]
  exact Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hq.ne').mpr hx) hd

theorem num_congruence [NeZero q] (hx : IsUnit (z.1 : ZMod q))
    (hy : IsUnit (z.2 : ZMod q)) (c d : ZMod q) :
    (num c.val d.val z : ZMod q) = phase c d z * ((z.1 : ZMod q)*z.2) := by
  simp only [num,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact clear_phase hx hy rfl

theorem num_depth [NeZero q] (hx : IsUnit (z.1 : ZMod q)) (hy : IsUnit (z.2 : ZMod q))
    (c d : ZMod q) :
    part q (num c.val d.val z) = depth (phase c d z) := by
  have he (n : ℕ) (hn : n ∣ q) :
      n ∣ (num c.val d.val z).natAbs ↔ n ∣ (phase c d z).val := by
    have eq := congrArg (ZMod.castHom hn (ZMod n)) (num_congruence hx hy c d)
    simp only [map_intCast,map_mul] at eq
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_eq_zero_iff,eq]
    have hu := (red_input hn hx).mul (red_input hn hy)
    rw [← red_eq hn]
    exact ⟨fun hh => hu.mul_right_cancel (hh.trans (zero_mul _).symm),
      fun hh => by change red n _ = 0 at hh; rw [hh,zero_mul]⟩
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (part_dvd _ _) ((he _ (part_dvd _ _)).mp (part_dvd_abs _ _)))
    (Nat.dvd_gcd (depth_dvd _) ((he _ (depth_dvd _)).mpr (Nat.gcd_dvd_right _ _)))

theorem input_clean [NeZero q] (hp : p.Prime) (hd : p ∣ q)
    (hx : IsUnit (z.1 : ZMod q)) (hy : IsUnit (z.2 : ZMod q))
    (he : ord p (depth (phase c d z)) = s) (hs : s < ord p q) :
    Clean c.val d.val p s z := by
  rw [← num_depth hx hy] at he
  refine ⟨regular_of_unit hp (red_input hd hx),regular_of_unit hp (red_input hd hy),?_⟩
  exact he ▸ exact_part hp (NeZero.pos q) (he.trans_lt hs)

theorem given_agreement (p : ℕ)
    (h₁ : (h : ℤ) ∣ w.1-z.1) (h₂ : (h : ℤ) ∣ w.2-z.2) : Agree p (ord p h) z w :=
  ⟨(ord_dvd _ _).trans (dvd_sub_comm.mp h₁),(ord_dvd _ _).trans (dvd_sub_comm.mp h₂)⟩

theorem regular_coeff {a : ℕ} (hp : p.Prime) (ha : 0 < ord p a)
    (hc : IsUnit (red a c)) : Regular p (c.val : ℤ) := by
  have hd : p ∣ a := Nat.dvd_of_factorization_pos ha.ne'
  have ht := hc.map (ZMod.castHom hd (ZMod p))
  rw [red,map_natCast] at ht
  apply regular_of_unit hp
  rwa [Int.cast_natCast]

end BoxMoments.Pairing.Local
