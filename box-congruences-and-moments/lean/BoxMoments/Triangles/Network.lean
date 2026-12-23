module

public import BoxMoments.Periods.Wide

/-!
# Triangles of congruences and their singleton constraints
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch Finset

variable {m l r X Y Z : ℕ} {E : Points} {x y z u v w : ℤ}

theorem all_units {a : ℤ} (h : ∀ p : ℕ, p.Prime → p ∣ m → IsUnit (a:ZMod p)) :
    IsUnit (a:ZMod m) := by
  rw [Pairing.unit_iff,Nat.coprime_comm]
  exact Nat.coprime_of_dvd fun p hp hd => hp.coprime_iff_not_dvd.mp
    ((Pairing.unit_iff _ _ |>.mp (h p hp hd)).symm)

theorem Edge.derivative (e : Edge m) (y : ℤ) :
    IsUnit ((e.A+e.C*y:ℤ):ZMod m) := by
  apply all_units
  intro p hp hd
  obtain ⟨ha,_,hc⟩ := e.regular p hp hd
  rw [Int.cast_add,Int.cast_mul,hc,zero_mul,add_zero]
  exact ha

theorem Edge.fix_right {e : Edge m} (h : e.Solves x y) (h' : e.Solves u y) :
    (m:ℤ) ∣ x-u := by
  apply Secants.cancel (e.derivative y)
  convert! dvd_sub h h' using 1
  simp only [Edge.value,Int.cast_id]
  ring

theorem Edge.fix_left {e : Edge m} (h : e.Solves x y) (h' : e.Solves x v) :
    (m:ℤ) ∣ y-v :=
  Edge.fix_right ((e.swap_iff _ _).mpr h) ((e.swap_iff _ _).mpr h')

structure Triangle where
  M : ℕ
  L : ℕ
  R : ℕ
  hm : 0 < M
  hl : 0 < L
  hr : 0 < R
  ml : M.Coprime L
  mr : M.Coprime R
  lr : L.Coprime R
  center : Edge M
  left : Edge L
  right : Edge R

def Frame.System.triangle {S : Frame} (J : Frame.System S) : Triangle :=
  ⟨S.T*S.F,S.L,S.R,Nat.mul_pos S.ht S.hf,S.hl,S.hr,S.cl,S.cr,S.lr,J.core,J.left,J.right⟩

namespace Triangle

variable (T : Triangle)

def N := T.M*T.L*T.R

def On (E : Points) := ∀ t ∈ E,
  T.center.Solves (one t) (two t) ∧ T.left.Solves (one t) (three t) ∧
  T.right.Solves (two t) (three t)

structure Sites (E : Points) (X Y Z : ℕ) : Prop where
  box : Box E X Y Z
  solves : T.On E
  x : 0 < X
  y : 0 < Y
  z : 0 < Z
  first : X ≤ T.M*T.L
  second : Y ≤ T.M*T.R
  third : Z ≤ T.L*T.R

variable {T}

theorem Sites.subset (h : T.Sites E X Y Z) {U : Points} (hu : U ⊆ E) :
    T.Sites U X Y Z :=
  ⟨⟨h.box.first.subset hu,h.box.second.subset hu,h.box.third.subset hu⟩,
    fun _ hz => h.solves _ (hu hz),h.x,h.y,h.z,h.first,h.second,h.third⟩

theorem same (hl : (l:ℤ) ∣ x-y) (hr : (r:ℤ) ∣ x-y) (hc : l.Coprime r)
    (hs : (x-y).natAbs < l*r) : x = y := by
  have hd := hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hl) (Int.natCast_dvd.mp hr)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.natCast_dvd.mpr hd) (by rwa [Int.natAbs_natCast]))

variable {s t : Triple}

theorem Sites.determine (h : T.Sites E X Y Z) (hs : s ∈ E) (ht : t ∈ E)
    (hx : one s = one t) (hy : two s = two t) : s = t := by
  obtain ⟨_,hl,hr⟩ := h.solves s hs
  obtain ⟨_,hl',hr'⟩ := h.solves t ht
  rw [hx] at hl
  rw [hy] at hr
  have he := same (Edge.fix_left hl hl') (Edge.fix_left hr hr') T.lr
    ((h.box.third s hs t ht).trans_le h.third)
  exact Prod.ext hx (Prod.ext hy he)

theorem Sites.fixXZ (h : T.Sites E X Y Z) (hs : s ∈ E) (ht : t ∈ E)
    (hx : one s = one t) (hz : three s = three t) : s = t := by
  obtain ⟨hc,_,hr⟩ := h.solves s hs
  obtain ⟨hc',_,hr'⟩ := h.solves t ht
  rw [hx] at hc
  rw [hz] at hr
  exact h.determine hs ht hx (same (Edge.fix_left hc hc') (Edge.fix_right hr hr')
    T.mr ((h.box.second s hs t ht).trans_le h.second))

theorem Sites.fixYZ (h : T.Sites E X Y Z) (hs : s ∈ E) (ht : t ∈ E)
    (hy : two s = two t) (hz : three s = three t) : s = t := by
  obtain ⟨hc,hl,_⟩ := h.solves s hs
  obtain ⟨hc',hl',_⟩ := h.solves t ht
  rw [hy] at hc
  rw [hz] at hl
  exact h.determine hs ht (same (Edge.fix_right hc hc') (Edge.fix_right hl hl')
    T.ml ((h.box.first s hs t ht).trans_le h.first)) hy

end Triangle

end BoxMoments.Periods
