module

public import BoxMoments.Projection.Parameters

/-!
# The least positive multiplier on any prescribed period ray

Minimality on a single ray suffices. This also describes the period
subgroup of that ray by divisibility.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction

variable {m g k : ℕ} {F : Law} {x y : ℤ} {J : System} {w v : Triple}

theorem multiple_iff (hm : 0 < m) :
    F.Period m (x*g) (y*g) ↔
      rest m (F.C*x) ∣ g ∧ rest m (F.C*y) ∣ g ∧ rest m (F.A*x+F.B*y) ∣ g := by
  rw [scaled_period,rest_iff hm,rest_iff hm,rest_iff hm]
  simp only [mul_comm (g:ℤ)]

theorem combine (hm : 0 < m) (h : F.Period m (x*g) (y*g))
    (h' : F.Period m (x*k) (y*k)) :
    F.Period m (x*(g.gcd k:ℕ)) (y*(g.gcd k:ℕ)) := by
  rw [multiple_iff hm] at *
  exact ⟨Nat.dvd_gcd h.1 h'.1,Nat.dvd_gcd h.2.1 h'.2.1,Nat.dvd_gcd h.2.2 h'.2.2⟩

theorem enlarge (hm : 0 < m) (h : F.Period m (x*g) (y*g)) (hd : g ∣ k) :
    F.Period m (x*k) (y*k) := by
  rw [multiple_iff hm] at *
  exact ⟨h.1.trans hd,h.2.1.trans hd,h.2.2.trans hd⟩

namespace System

theorem Period.gcd (h : J.Period (scale g v)) (h' : J.Period (scale k v)) :
    J.Period (scale (g.gcd k) v) :=
  ⟨combine J.hm h.first h'.first,combine J.hn h.second h'.second,
    combine J.hl h.third h'.third⟩

theorem Period.mul (h : J.Period (scale g v)) (hd : g ∣ k) :
    J.Period (scale k v) :=
  ⟨enlarge J.hm h.first hd,enlarge J.hn h.second hd,enlarge J.hl h.third hd⟩

structure Ray (J : System) (v : Triple) where
  g : ℕ
  pos : 0 < g
  exact_period : ∀ k, J.Period (scale k v) ↔ g ∣ k

namespace Ray

variable (R : J.Ray v)

theorem exists_of (hp : J.Period (scale k v)) (hk : 0 < k) : Nonempty (J.Ray v) := by
  classical
  have H : ∃ g, 0 < g ∧ J.Period (scale g v) := ⟨k,hk,hp⟩
  obtain ⟨hg,h⟩ := Nat.find_spec H
  refine ⟨⟨_,hg,fun n => ⟨fun hn => ?_,h.mul⟩⟩⟩
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)).antisymm
    (Nat.find_min' H ⟨Nat.gcd_pos_of_pos_left _ hg,h.gcd hn⟩))

theorem period : J.Period (scale R.g v) := (R.exact_period _).mpr (dvd_refl _)

theorem dvd : R.g ∣ J.N :=
  ((R.exact_period _).mp R.period.cut).trans (Nat.gcd_dvd_right _ _)

theorem account : R.g * J.projected R.g = J.N := accounting R.dvd

theorem area {S : Size} {G : ℕ} {D : Basis v} (hk : 0 < k) (hp : J.Period (scale k v))
    (hs : S.radius (scale k v) * (6*G) ≤ J.N)
    (hw : S.width D.a * S.width D.b ≤ 6 * S.radius v) :
    S.width D.a * S.width D.b * G ≤ J.projected R.g := by
  apply Nat.le_of_mul_le_mul_left _ R.pos
  rw [R.account]
  apply le_trans _ hs
  rw [Size.radius_scale]
  apply (Nat.mul_le_mul (Nat.le_of_dvd hk ((R.exact_period k).mp hp))
    (Nat.mul_le_mul_right G hw)).trans
  exact le_of_eq (by ring)

end Ray

end System

end BoxMoments.Projection
