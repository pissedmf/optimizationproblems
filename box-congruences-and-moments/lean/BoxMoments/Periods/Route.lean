module

public import BoxMoments.Periods.Boxes

/-!
# Orienting the lift

Swapping the first two coordinates allows the same recovery argument
whichever component of the period is large.
-/

@[expose] public section

namespace BoxMoments.Periods.Frame

variable {S : Frame} {X Y Z G d : ℕ} {D : Axes}

def swap (S : Frame) : Frame :=
  ⟨S.T,S.F,S.R,S.L,S.B,S.A,S.ht,S.hf,S.hr,S.hl,S.cr,S.cl,S.lr.symm,S.second,S.first,S.size⟩

theorem swap_N (S : Frame) : S.swap.N = S.N := by simp only [N,swap]; ring

theorem swap_projected (S : Frame) (a b : ℤ) :
    S.swap.projected b a = S.projected a b := by
  simp only [projected,middle,swap,add_comm (S.B*b)]; ring

theorem swap_scale (S : Frame) (a b : ℤ) : S.swap.scale b a = S.scale a b := by
  simp only [scale,main,middle,swap,add_comm (S.B*b)]; ring

structure Route (S : Frame) (D : Axes) (X Y Z G : ℕ) : Prop where
  first : D.a ≠ 0
  left : D.a.natAbs*Y*Z*G ≤ S.projected D.a D.b
  right : D.b.natAbs*X*Z*G ≤ S.projected D.a D.b
  lift : X*Z*G ≤ D.a.natAbs*S.scale D.a D.b

theorem Wide.orient (h : S.Wide X Y Z G) :
    (∃ D, S.Route D X Y Z G) ∨ ∃ D, S.swap.Route D Y X Z G := by
  obtain ⟨t⟩ := h.choose
  rcases t.lift with ht | ht
  · obtain ⟨c,d,hd⟩ := Axes.extend t.cop
    exact Or.inl ⟨⟨_,_,c,d,hd⟩,t.first,t.left,t.right,ht⟩
  obtain ⟨c,d,hd⟩ := Axes.extend t.cop.symm
  right
  exact ⟨⟨t.b,t.a,c,d,hd⟩,t.second,t.right.trans_eq (S.swap_projected _ _).symm,
    t.left.trans_eq (S.swap_projected _ _).symm,
    ht.trans_eq (congrArg (t.b.natAbs * ·) (S.swap_scale _ _).symm)⟩

theorem Route.costs (h : S.Route D X Y Z (G^2)) (hy : 0 < Y) (hz : 0 < Z)
    (hg : 3*(d+1) ≤ G) :
    S.projected D.a D.b ≤ S.N ∧ D.a.natAbs*S.scale D.a D.b ≤ S.N ∧
    (D.a.natAbs*Y+D.b.natAbs*X)*Z*G ≤ S.projected D.a D.b ∧
    3*(d+1)*Z*X*G ≤ D.a.natAbs*S.scale D.a D.b := by
  have hp : 0 < G := by omega
  have ha := (Nat.le_mul_of_pos_right D.a.natAbs hy).trans
    ((Nat.le_mul_of_pos_right _ hz).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos hp 2)).trans h.left))
  refine ⟨(Nat.le_mul_of_pos_right _ (S.scale_pos _ _)).trans_eq (S.factor _ _),
    (Nat.mul_le_mul_right _ ha).trans_eq (S.factor _ _),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = D.a.natAbs*Y*Z*G^2+D.b.natAbs*X*Z*G^2 := by ring
      _ ≤ S.projected D.a D.b+S.projected D.a D.b := Nat.add_le_add h.left h.right
      _ ≤ _ := by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.mul_le_mul_right G (Nat.mul_le_mul_right X (Nat.mul_le_mul_right Z hg))).trans
    ((show G*Z*X*G = X*Z*G^2 by ring).trans_le h.lift)

end BoxMoments.Periods.Frame
