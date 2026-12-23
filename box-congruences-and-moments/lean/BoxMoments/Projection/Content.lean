module

public import BoxMoments.Projection.System

/-!
# Content of a shortest period

On each edge the surviving modulus is m / gcd(m,g). Their product is
exactly N/g, since a shortest displacement cannot have excess content.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction

variable {m g N : ℕ} {F : Law} {u v : ℤ}

theorem scaled_period :
    F.Period m (u*g) (v*g) ↔ (m:ℤ) ∣ (g:ℤ)*(F.C*u) ∧
      (m:ℤ) ∣ (g:ℤ)*(F.C*v) ∧ (m:ℤ) ∣ (g:ℤ)*(F.A*u+F.B*v) := by
  rw [Law.period_iff,show F.C*(u*g) = (g:ℤ)*(F.C*u) by ring,
    show F.C*(v*g) = (g:ℤ)*(F.C*v) by ring,
    show F.A*(u*g)+F.B*(v*g) = (g:ℤ)*(F.A*u+F.B*v) by ring]

theorem remove (hm : 0 < m) (h : F.Period m (u*g) (v*g)) :
    F.Period (rest m g) u v := by
  rw [scaled_period] at h
  rw [Law.period_iff,divides hm,divides hm,divides hm]
  exact h

theorem shorten (hd : m ∣ N) (h : F.Period m (u*g) (v*g)) :
    F.Period m (u*(g.gcd N:ℕ)) (v*(g.gcd N:ℕ)) := by
  have aux (x : ℤ) (hh : (m:ℤ) ∣ (g:ℤ)*x) : (m:ℤ) ∣ (g.gcd N:ℕ)*x := by
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at *
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hh (dvd_mul_of_dvd_left hd _)
  rw [scaled_period] at *
  exact ⟨aux _ h.1,aux _ h.2.1,aux _ h.2.2⟩

namespace System

variable {J : System} {S : Size} {w : Triple}

theorem Period.cut (hp : J.Period (scale g w)) :
    J.Period (scale (g.gcd J.N) w) where
  first := shorten (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hp.first
  second := shorten (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hp.second
  third := shorten (dvd_mul_left _ _) hp.third

theorem Minimum.dvd (h : J.Minimum S (scale g w)) (hg : 0 < g) : g ∣ J.N := by
  have hw : w ≠ 0 := by
    intro he
    apply h.ne
    simp [scale,he,one,two,three]
  have hz : scale (g.gcd J.N) w ≠ 0 := by
    intro he
    have hh := S.radius_scale (g.gcd J.N) w
    rw [he] at hh
    have hp := Nat.mul_pos (Nat.gcd_pos_of_pos_left J.N hg) (S.radius_pos hw)
    simp only [Size.radius,one,two,three,Prod.fst_zero,Prod.snd_zero,
      Int.natAbs_zero,zero_mul,max_self] at hh
    exact hp.ne' hh.symm
  have hh := h.least _ hz h.period.cut
  rw [Size.radius_scale,Size.radius_scale] at hh
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)).antisymm
    (Nat.le_of_mul_le_mul_right hh (S.radius_pos hw)))

def projected (J : System) (g : ℕ) := rest J.m g * rest J.n g * rest J.l g

theorem accounting (hd : g ∣ J.N) : g * J.projected g = J.N := by
  have he : cut J.m g * cut J.n g * cut J.l g = g := by
    unfold cut
    simp only [Int.natAbs_natCast,Nat.gcd_comm _ g]
    rw [← J.mn.gcd_mul,← (J.ml.mul_left J.nl).gcd_mul]
    exact Nat.gcd_eq_left_iff_dvd.mpr hd
  calc
    _ = (cut J.m g * cut J.n g * cut J.l g) * J.projected g :=
      congrArg (fun k => k * J.projected g) he.symm
    _ = cut J.m g * rest J.m g * (cut J.n g * rest J.n g) * (cut J.l g * rest J.l g) := by
      unfold projected
      ring
    _ = J.N := by rw [cut_rest,cut_rest,cut_rest]; rfl

end System

end BoxMoments.Projection
