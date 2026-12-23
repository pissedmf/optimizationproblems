module

public import BoxMoments.Periods.Scale

/-!
# Simultaneously small boxes for projection and lift

Both projection widths are controlled. At least one of the two
components of the shortest period on the ray is large enough for
lifting the corresponding coordinate with the third coordinate.
-/

@[expose] public section

namespace BoxMoments.Periods.Frame

variable {S : Frame} {X Y Z G : ℕ} {a b : ℤ}

theorem Fits.shrink {k : ℕ} (hk : 0 < k) (hc : IsCoprime a b)
    (h : S.Period (a*k) (b*k)) (hf : S.Fits X Y Z G (a*k) (b*k)) :
    a.natAbs*Y*Z*G ≤ S.projected a b ∧ b.natAbs*X*Z*G ≤ S.projected a b := by
  have hl := Nat.le_of_dvd hk ((scale_iff hc).mpr h)
  have hh (c : ℤ) (U : ℕ) (he : (c*k).natAbs*U*Z*G ≤ S.N) :
      c.natAbs*U*Z*G ≤ S.projected a b := by
    rw [Int.natAbs_mul,Int.natAbs_natCast] at he
    apply Nat.le_of_mul_le_mul_right _ (S.scale_pos a b)
    calc
      _ = c.natAbs*S.scale a b*U*Z*G := by ring
      _ ≤ c.natAbs*k*U*Z*G := by gcongr
      _ ≤ S.projected a b * S.scale a b := he.trans_eq (S.factor a b).symm
  exact ⟨hh _ _ hf.1,hh _ _ hf.2⟩

theorem Wide.lower (h : S.Wide X Y Z G) (hc : IsCoprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    X*Z*G ≤ a.natAbs*S.scale a b ∨ Y*Z*G ≤ b.natAbs*S.scale a b := by
  have hv := (scale_iff (S := S) hc).mp (dvd_refl (S.scale a b))
  have hn := (S.scale_pos a b).ne'
  have h₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero ha
    (Int.natCast_ne_zero.mpr hn))) (Int.natCast_dvd.mp hv.1)
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hb
    (Int.natCast_ne_zero.mpr hn))) (Int.natCast_dvd.mp hv.2.1)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h₁ h₂
  by_contra! ht
  have hxy := Nat.mul_lt_mul_of_lt_of_le ht.1 ht.2.le
    (Nat.mul_pos (Nat.mul_pos h.y h.z) h.gap)
  apply hxy.not_ge
  calc
    _ = X*Y*Z^2*G^2 := by ring
    _ ≤ S.T*S.L*S.R := h.area
    _ ≤ S.F^2*S.L*S.R := by gcongr; exact S.size
    _ = S.F*S.L*(S.F*S.R) := by ring
    _ ≤ _ := Nat.mul_le_mul h₁ h₂

structure Direction (S : Frame) (X Y Z G : ℕ) where
  a : ℤ
  b : ℤ
  cop : IsCoprime a b
  first : a ≠ 0
  second : b ≠ 0
  left : a.natAbs*Y*Z*G ≤ S.projected a b
  right : b.natAbs*X*Z*G ≤ S.projected a b
  lift : X*Z*G ≤ a.natAbs*S.scale a b ∨ Y*Z*G ≤ b.natAbs*S.scale a b

theorem Wide.choose (h : S.Wide X Y Z G) : Nonempty (Direction S X Y Z G) := by
  obtain ⟨u,v,hu,hv,hp,hf⟩ := h.exists
  obtain ⟨a,b,k,hc,ha,hb,hk,rfl,rfl⟩ := primitive hu hv
  have hh := hf.shrink hk hc hp
  exact ⟨⟨a,b,hc,ha,hb,hh.1,hh.2,h.lower hc ha hb⟩⟩

theorem Direction.width (d : Direction S X Y Z G) :
    (d.a.natAbs*Y+d.b.natAbs*X)*Z*G ≤ 2*S.projected d.a d.b := by
  rw [add_mul,add_mul,two_mul]
  exact Nat.add_le_add d.left d.right

end BoxMoments.Periods.Frame
