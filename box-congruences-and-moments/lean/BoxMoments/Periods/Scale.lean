module

public import BoxMoments.Periods.Content

/-!
# Exact complementary moduli for projection and lift

The period multiplier is characterized by divisibility, so shrinking
the original pair cannot cost any projection width.
-/

@[expose] public section

namespace BoxMoments.Periods.Frame

variable (S : Frame) (a b : ℤ)

def middle := S.A*a+S.B*b

def main := rest S.T (S.middle a b) * S.F

def scale := S.main a b * rest S.L a * rest S.R b

def projected := cut S.T (S.middle a b) * cut S.L a * cut S.R b

theorem main_dvd : S.main a b ∣ S.T*S.F := Nat.mul_dvd_mul (rest_dvd _ _) (dvd_refl _)

theorem factor : S.projected a b * S.scale a b = S.N := by
  rw [projected,scale,main,N]
  convert congrArg (fun x => x * S.F * S.L * S.R) (cut_rest S.T (S.middle a b)) using 1
  conv_rhs =>
    rhs
    rw [← cut_rest S.R b]
  conv_rhs =>
    lhs; rhs
    rw [← cut_rest S.L a]
  ring

theorem scale_pos : 0 < S.scale a b :=
  Nat.pos_of_dvd_of_pos (show S.scale a b ∣ S.N by rw [← S.factor a b]; exact dvd_mul_left _ _) S.pos

theorem projected_pos : 0 < S.projected a b :=
  Nat.pos_of_dvd_of_pos (show S.projected a b ∣ S.N by rw [← S.factor a b]; exact dvd_mul_right _ _) S.pos

variable {S a b} {k : ℕ}

theorem cop_mul {m n : ℕ} (h : m.Coprime n) : m*n ∣ k ↔ m ∣ k ∧ n ∣ k :=
  ⟨fun hd => ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩,
    fun ⟨hl,hr⟩ => h.mul_dvd_of_dvd_of_dvd hl hr⟩

theorem scale_iff (hc : IsCoprime a b) :
    S.scale a b ∣ k ↔ S.Period (a*k) (b*k) := by
  have h₁ := (S.cl.of_dvd_left (S.main_dvd a b)).of_dvd_right (rest_dvd S.L a)
  have h₂ := (S.cr.of_dvd_left (S.main_dvd a b)).of_dvd_right (rest_dvd S.R b)
  have h₃ := (S.lr.of_dvd_left (rest_dvd S.L a)).of_dvd_right (rest_dvd S.R b)
  rw [scale,cop_mul (h₂.mul_left h₃),cop_mul h₁,main,central S.ht S.hf,rest_iff S.hl,rest_iff S.hr,
    middle,Period,add_mul,mul_assoc S.A,mul_assoc S.B]
  constructor
  · rintro ⟨⟨⟨hf,he⟩,hl⟩,hr⟩
    have hL := S.cl.of_dvd_left (dvd_mul_left S.F S.T)
    have hR := S.cr.of_dvd_left (dvd_mul_left S.F S.T)
    have hi : (S.F:ℤ) ∣ k := Int.natCast_dvd_natCast.mpr hf
    refine ⟨Int.natCast_dvd.mpr (hL.mul_dvd_of_dvd_of_dvd ?_ (Int.natCast_dvd.mp hl)),
      Int.natCast_dvd.mpr (hR.mul_dvd_of_dvd_of_dvd ?_ (Int.natCast_dvd.mp hr)),he⟩
    · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right hi _)
    exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right hi _)
  rintro ⟨hl,hr,he⟩
  have dl := Int.ofNat_dvd.mpr (dvd_mul_right S.F S.L)
  have dr := Int.ofNat_dvd.mpr (dvd_mul_right S.F S.R)
  exact ⟨⟨⟨common hc (dl.trans hl) (dr.trans hr),he⟩,
    (Int.ofNat_dvd.mpr (dvd_mul_left _ _)).trans hl⟩,
    (Int.ofNat_dvd.mpr (dvd_mul_left _ _)).trans hr⟩

end BoxMoments.Periods.Frame
