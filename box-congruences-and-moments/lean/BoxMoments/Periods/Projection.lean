module

public import BoxMoments.Periods.Expansion

/-!
# Projecting the solution set to two coordinates

No loss of prime powers occurs when the three projected equations
are combined. The three cuts have pairwise disjoint supports.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Periods

open Patch

abbrev Triple := ℤ × ℤ × ℤ
abbrev Points := Finset Triple

def Axes.project (D : Axes) (t : Triple) := (D.across t.1 t.2.1,t.2.2)

namespace Frame.System

variable {S : Frame} (J : System S) (D : Axes) {E : Points}

def On (E : Points) := ∀ t ∈ E, J.Solves t.1 t.2.1 t.2.2

theorem project_at {x y w : ℤ} (h : J.Solves x y w) :
    satisfies (mid S D) (J.core.radial D.c D.d) (D.across x y,w) ∧
    satisfies (cut S.L D.a) (J.left.lateral D.c) (D.across x y,w) ∧
    satisfies (cut S.R D.b) (J.right.lateral D.d) (D.across x y,w) := by
  simp only [satisfies_iff,Edge.at_radial,Edge.at_lateral]
  have he := J.expand D (D.across x y) (D.along x y)
  rw [D.left,D.right] at he
  have hl := J.left.expand D.a D.c (D.across x y) (D.along x y) w
  have hr := J.right.expand D.b D.d (D.across x y) (D.along x y) w
  rw [← Axes.first,D.left] at hl
  rw [← Axes.second,D.right] at hr
  have h₁ := (Int.ofNat_dvd.mpr (mid_dvd (S := S) D)).trans h.1
  have h₂ := (Int.ofNat_dvd.mpr (cut_dvd S.L D.a)).trans h.2.1
  have h₃ := (Int.ofNat_dvd.mpr (cut_dvd S.R D.b)).trans h.2.2
  rw [he,dvd_add_left (dvd_mul_right _ _)] at h₁
  rw [hl,dvd_add_left (dvd_mul_right _ _)] at h₂
  rw [hr,dvd_add_left (dvd_mul_right _ _)] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem project_batch (h : J.On E) :
    Batch (S.projected D.a D.b) 3 (E.image D.project) (J.tests D) := by
  have pts : ∀ z ∈ E.image D.project,
      satisfies (mid S D) (J.core.radial D.c D.d) z ∧
      satisfies (cut S.L D.a) (J.left.lateral D.c) z ∧
      satisfies (cut S.R D.b) (J.right.lateral D.d) z := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact J.project_at D (h t ht)
  refine triple (le_refl 3) (mid_pos D)
    (Nat.pos_of_dvd_of_pos (cut_dvd S.L D.a) S.hl)
    (Nat.pos_of_dvd_of_pos (cut_dvd S.R D.b) S.hr)
    ((S.cl.of_dvd_left (mid_dvd D)).of_dvd_right (cut_dvd _ _))
    ((S.cr.of_dvd_left (mid_dvd D)).of_dvd_right (cut_dvd _ _))
    ((S.lr.of_dvd_left (cut_dvd _ _)).of_dvd_right (cut_dvd _ _))
    ⟨(J.core.radial_degree _ _).trans (by decide),fun z hz => (pts z hz).1,?_⟩
    ⟨(J.left.lateral_degree _).trans (by decide),fun z hz => (pts z hz).2.1,?_⟩
    ⟨(J.right.lateral_degree _).trans (by decide),fun z hz => (pts z hz).2.2,?_⟩
  · exact fun _ hp hd z _ => J.reg D hp hd z
  · exact fun _ hp hd z _ => J.left.lateral_regular hp (hd.trans (cut_dvd _ _)) _ z
  exact fun _ hp hd z _ => J.right.lateral_regular hp (hd.trans (cut_dvd _ _)) _ z

structure OnChart (P Q : ℤ[X]) : Prop where
  center : (mid S D:ℤ[X]) ∣ J.core.value ((D.c:ℤ[X])*P) ((D.d:ℤ[X])*P)
  left : (cut S.L D.a:ℤ[X]) ∣ J.left.value ((D.c:ℤ[X])*P) Q
  right : (cut S.R D.b:ℤ[X]) ∣ J.right.value ((D.d:ℤ[X])*P) Q

theorem onChart {U : SiteSet} {d : ℕ} (W : PlanarPiece U (J.tests D) d) :
    J.OnChart D W.P W.Q := by
  have h := W.equations
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,identity_dvd,Edge.at_radial,Edge.at_lateral] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

end Frame.System

end BoxMoments.Periods
