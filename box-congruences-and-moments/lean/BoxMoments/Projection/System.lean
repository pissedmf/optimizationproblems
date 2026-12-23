module

public import BoxMoments.Projection.Index
public import BoxMoments.Projection.Packing
public import BoxMoments.Projection.Reduction
public import BoxMoments.Obstruction.Conclusion

/-!
# Three pairwise coprime edge equations

The period lattice has a nonzero shortest displacement. Its radius
obeys a cubic bound with the three exact local indices.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction

structure System where
  m : ℕ
  n : ℕ
  l : ℕ
  hm : 0 < m
  hn : 0 < n
  hl : 0 < l
  mn : m.Coprime n
  ml : m.Coprime l
  nl : n.Coprime l
  a : Edge m
  b : Edge n
  c : Edge l

namespace System

variable (J : System)

def N := J.m*J.n*J.l

def K := rest J.m J.a.C * rest J.n J.b.C * rest J.l J.c.C

theorem pos : 0 < J.N := Nat.mul_pos (Nat.mul_pos J.hm J.hn) J.hl

structure Period (w : Triple) : Prop where
  first : (Local.law J.a).Period J.m (one w) (two w)
  second : (Local.law J.b).Period J.n (two w) (three w)
  third : (Local.law J.c).Period J.l (three w) (one w)

def record (w : Triple) :=
  (Local.key J.a (one w) (two w),Local.key J.b (two w) (three w),
    Local.key J.c (three w) (one w))

theorem diff {x y : Triple} (h : J.record x = J.record y) : J.Period (x-y) := by
  simp only [record,Prod.mk.injEq,Local.classify J.a J.hm,Local.classify J.b J.hn,
    Local.classify J.c J.hl] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem nonzero : ∃ w, w ≠ 0 ∧ J.Period w := by
  have hm : (J.m:ℤ) ∣ J.N := Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hl : (J.l:ℤ) ∣ J.N := Int.ofNat_dvd.mpr (dvd_mul_left _ _)
  exact ⟨(J.N,0,0),fun h => Int.natCast_ne_zero.mpr J.pos.ne' (congrArg one h),
    Law.multiple _ hm (dvd_zero _),Law.multiple _ (dvd_zero _) (dvd_zero _),
    Law.multiple _ (dvd_zero _) hl⟩

structure Minimum (S : Size) (w : Triple) : Prop where
  ne : w ≠ 0
  period : J.Period w
  least : ∀ z, z ≠ 0 → J.Period z → S.radius w ≤ S.radius z

theorem shortest (S : Size) : ∃ w, J.Minimum S w := by
  classical
  obtain ⟨u,hu,he⟩ := J.nonzero
  have h : ∃ k, ∃ w, w ≠ 0 ∧ J.Period w ∧ S.radius w = k := ⟨_,u,hu,he,rfl⟩
  obtain ⟨w,hw,hp,hk⟩ := Nat.find_spec h
  exact ⟨w,hw,hp,fun z hz ht => hk.le.trans (Nat.find_min' h ⟨z,hz,ht,rfl⟩)⟩

variable {J} {S : Size} {w : Triple}

theorem Minimum.bound (h : J.Minimum S w) :
    S.radius w ^ 3 ≤ J.N*J.K*S.volume^2 := by
  let : NeZero J.m := ⟨J.hm.ne'⟩
  let : NeZero J.n := ⟨J.hn.ne'⟩
  let : NeZero J.l := ⟨J.hl.ne'⟩
  let : NeZero (rest J.m J.a.C) := ⟨(rest_pos J.hm _).ne'⟩
  let : NeZero (rest J.n J.b.C) := ⟨(rest_pos J.hn _).ne'⟩
  let : NeZero (rest J.l J.c.C) := ⟨(rest_pos J.hl _).ne'⟩
  have hb := S.packing J.record (S.radius_pos h.ne)
    (fun _ _ he hz => h.least _ hz (J.diff he))
  simp only [Fintype.card_prod,ZMod.card] at hb
  apply hb.trans
  unfold N K
  exact le_of_eq (by ring)

end System

end BoxMoments.Projection
