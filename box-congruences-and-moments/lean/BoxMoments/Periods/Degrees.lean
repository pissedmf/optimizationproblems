module

public import BoxMoments.Periods.Chart

/-!
# Uniform degree bounds for all lift tests
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Polynomial Patch

variable {P Q U : ℤ[X]} {m d : ℕ}

theorem int_mul (a : ℤ) (P : ℤ[X]) : ((a:ℤ[X])*P).natDegree ≤ P.natDegree := by
  rw [← (show C a = (a:ℤ[X]) from map_intCast C a)]
  exact natDegree_C_mul_le _ _

theorem int_degree (a : ℤ) : (a:ℤ[X]).natDegree = 0 := by
  rw [← (show C a = (a:ℤ[X]) from map_intCast C a),natDegree_C]

theorem remove_denom (hm : 0 < m) (h : P = (m:ℤ[X])*Q) :
    Q.natDegree = P.natDegree := by
  rw [h,← C_eq_natCast (R := ℤ),natDegree_C_mul (by positivity)]

theorem Edge.size (e : Edge m) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (e.value P Q).natDegree ≤ 2*d := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((int_mul _ _).trans ?_) ((int_mul _ _).trans ?_)))
    ((natDegree_mul_le).trans (Nat.add_le_add ((int_mul _ _).trans hp) hq |>.trans ?_))) <;>
    omega

theorem Edge.slope_size (e : Edge m) (a : ℤ) (hq : Q.natDegree ≤ d) :
    (e.slope a Q).natDegree ≤ d :=
  (int_mul _ _).trans ((natDegree_add_le _ _).trans (max_le
    (by rw [int_degree]; exact Nat.zero_le _) ((int_mul _ _).trans hq)))

namespace Frame.System.Chart

variable {S : Frame} {J : System S} {D : Axes} (H : Chart J D P Q)

theorem sizes (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    H.centerSlice.Small d ∧ H.leftSlice.Small d ∧ H.rightSlice.Small d := by
  have h₁ := (int_mul D.c _).trans hp
  have h₂ := (int_mul D.d _).trans hp
  refine ⟨⟨(remove_denom (mid_pos D) H.center).trans_le (J.core.size h₁ h₂),?_⟩,
    ⟨(remove_denom (Nat.pos_of_dvd_of_pos (cut_dvd _ _) S.hl) H.left).trans_le
      (J.left.size h₁ hq),J.left.slope_size D.a hq⟩,
    ⟨(remove_denom (Nat.pos_of_dvd_of_pos (cut_dvd _ _) S.hr) H.right).trans_le
      (J.right.size h₂ hq),J.right.slope_size D.b hq⟩⟩
  let z : ℤ := (rest S.T (S.middle D.a D.b) : ℤ)*J.C*(D.a*D.d+D.b*D.c)
  have he : H.centerSlice.linear =
      (residual S.T (S.middle D.a D.b) : ℤ[X])+(z:ℤ[X])*P := by
    simp only [centerSlice,slope,z,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  rw [he]
  exact (natDegree_add_le _ _).trans
    (max_le (by rw [int_degree]; exact Nat.zero_le _) ((int_mul _ _).trans hp))

theorem bounds (hd : 1 ≤ d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (offset (base D P)).totalDegree ≤ d ∧
    (H.centerSlice.form D.a (base D P)).totalDegree ≤ 2*d ∧
    (H.centerSlice.gradient (base D P)).totalDegree ≤ d ∧
    (H.leftSlice.form D.a (base D P)).totalDegree ≤ 2*d ∧
    (H.rightSlice.form D.a (base D P)).totalDegree ≤ 2*d := by
  obtain ⟨hc,hl,hr⟩ := H.sizes hp hq
  have hu : (base D P).natDegree ≤ d := (int_mul D.c _).trans hp
  obtain ⟨he,hf⟩ := H.centerSlice.degrees D.a _ hd hu hc
  exact ⟨(offset_degree _).trans (max_le hd hu),he,hf,
    (H.leftSlice.degrees _ _ hd hu hl).1,(H.rightSlice.degrees _ _ hd hu hr).1⟩

end Frame.System.Chart

end BoxMoments.Periods
