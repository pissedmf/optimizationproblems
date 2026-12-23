module

public import BoxMoments.Periods.Slice

/-!
# The inverse image of a projected polynomial chart

All three divided equations are necessary. The additional linear
test records integrality of the coordinate along the direction.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Periods.Frame.System

open Patch

variable {S : Frame} {J : System S} {D : Axes} {P Q : ℤ[X]}

structure Chart (J : System S) (D : Axes) (P Q : ℤ[X]) where
  U : ℤ[X]
  V : ℤ[X]
  W : ℤ[X]
  center : J.core.value ((D.c:ℤ[X])*P) ((D.d:ℤ[X])*P) = (mid S D:ℤ[X])*U
  left : J.left.value ((D.c:ℤ[X])*P) Q = (cut S.L D.a:ℤ[X])*V
  right : J.right.value ((D.d:ℤ[X])*P) Q = (cut S.R D.b:ℤ[X])*W

theorem OnChart.exists (h : J.OnChart D P Q) : Nonempty (Chart J D P Q) := by
  obtain ⟨U,hu⟩ := h.center
  obtain ⟨V,hv⟩ := h.left
  obtain ⟨W,hw⟩ := h.right
  exact ⟨⟨U,V,W,hu,hv,hw⟩⟩

namespace Chart

variable (H : Chart J D P Q) {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (v : R)

def base (D : Axes) (P : ℤ[X]) : ℤ[X] := (D.c:ℤ[X])*P

def centerSlice : Slice := ⟨H.U,J.slope D P,J.bend D⟩

def leftSlice : Slice := ⟨H.V,J.left.slope D.a Q,0⟩

def rightSlice : Slice := ⟨H.W,J.right.slope D.b Q,0⟩

def probes : TestList :=
  [(offset (base D P),D.a.natAbs),
   (H.centerSlice.form D.a (base D P),D.a.natAbs*S.main D.a D.b),
   (H.leftSlice.form D.a (base D P),D.a.natAbs*rest S.L D.a),
   (H.rightSlice.form D.a (base D P),D.a.natAbs*rest S.R D.b)]

theorem center_eq :
    J.core.value (D.first (f P) v) (D.second (f P) v) =
      (mid S D:R)*H.centerSlice.value D.a f v := by
  have he := congrArg f H.center
  simp only [Edge.map,map_mul,map_intCast,map_natCast] at he
  rw [J.expand,he]
  simp only [centerSlice,Slice.value,slope,map_add,map_mul,map_natCast,map_intCast]
  ring

theorem left_eq :
    J.left.value (D.first (f P) v) (f Q) = (cut S.L D.a:R)*H.leftSlice.value D.a f v := by
  have he := congrArg f H.left
  simp only [Edge.map,map_mul,map_intCast,map_natCast] at he
  rw [Axes.first,Edge.expand,he]
  simp only [leftSlice,Slice.value,Edge.slope,map_add,map_mul,map_intCast,Int.cast_zero]
  ring

theorem right_eq :
    J.right.value (D.second (f P) v) (f Q) = (cut S.R D.b:R)*H.rightSlice.value D.a f v := by
  have he := congrArg f H.right
  simp only [Edge.map,map_mul,map_intCast,map_natCast] at he
  rw [Axes.second,Edge.expand,he]
  simp only [rightSlice,Slice.value,Edge.slope,map_add,map_mul,map_intCast,Int.cast_zero]
  ring

def Pass (x : R) := ∀ t ∈ H.probes, (t.2:R) ∣ substitute (f X) x t.1

theorem lift_iff [IsDomain R] [CharZero R] (ha : D.a ≠ 0) :
    J.Solves (D.first (f P) v) (D.second (f P) v) (f Q) ↔
      H.Pass f (D.first (f P) v) := by
  have hm : mid S D*S.main D.a D.b = S.T*S.F := by
    rw [mid,main,← mul_assoc,cut_rest]
  simp only [Pass,probes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Solves,Edge.Solves]
  rw [H.centerSlice.divide D.a (base D P) f (mid_pos D) ha hm (H.center_eq f v),
    H.leftSlice.divide D.a (base D P) f (Nat.pos_of_dvd_of_pos (cut_dvd _ _) S.hl) ha
      (cut_rest _ _) (H.left_eq f v),
    H.rightSlice.divide D.a (base D P) f (Nat.pos_of_dvd_of_pos (cut_dvd _ _) S.hr) ha
      (cut_rest _ _) (H.right_eq f v)]
  rw [base,map_mul,map_intCast,Axes.first]
  refine (and_iff_right ?_).symm
  rw [offset_apply,map_mul,map_intCast,add_sub_cancel_left,Slice.cast_equiv]
  exact dvd_mul_right _ _

end Chart

end BoxMoments.Periods.Frame.System
