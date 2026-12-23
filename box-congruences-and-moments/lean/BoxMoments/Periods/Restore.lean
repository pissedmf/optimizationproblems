module

public import BoxMoments.Periods.Lift

/-!
# Recovering integral parametrizations in three coordinates
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods

open Patch

def param3 (A B C : ℤ[X]) (t : ℤ) : Triple := (A.eval t,B.eval t,C.eval t)

structure Piece {m l r : ℕ} (e : Edge m) (f : Edge l) (g : Edge r) (E : Points) (d : ℕ) where
  X : ℤ[X]
  Y : ℤ[X]
  Z : ℤ[X]
  nodes : Finset ℤ
  point : ∀ t ∈ nodes, param3 X Y Z t ∈ E
  inj : Set.InjOn (param3 X Y Z) nodes
  first : X.natDegree ≤ d
  second : Y.natDegree ≤ d
  third : Z.natDegree ≤ d
  center : e.Solves X Y
  left : f.Solves X Z
  right : g.Solves Y Z

variable {S : Frame} {J : Frame.System S} {D : Axes} {P Q : ℤ[X]} {d k : ℕ}
  {U : SiteSet} {E : Points}

namespace Frame.System.Chart

variable (H : Chart J D P Q)

theorem recover_piece (ha : D.a ≠ 0) (h : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : 1 ≤ d) (W : PlanarPiece U H.probes k) :
    ∃ V : ℤ[X], V.natDegree ≤ d*k ∧ W.Q = D.first (P.comp W.P) V ∧
      J.Solves W.Q (D.second (P.comp W.P) V) (Q.comp W.P) ∧
      (D.second (P.comp W.P) V).natDegree ≤ d*k ∧ (Q.comp W.P).natDegree ≤ d*k := by
  let f := compRingHom W.P
  have fx : f X = W.P := X_comp
  have ht : H.Pass f W.Q := by
    intro t htt
    rw [fx]
    exact identity_dvd.mp (W.equations _ htt)
  have hl := ht (offset (base D P),D.a.natAbs) (by simp [probes])
  change (D.a.natAbs:ℤ[X]) ∣ substitute (f X) W.Q (offset (base D P)) at hl
  rw [offset_apply,Slice.cast_equiv] at hl
  obtain ⟨V,hv⟩ := hl
  have he : W.Q = D.first (f P) V := by
    rw [sub_eq_iff_eq_add',base,map_mul,map_intCast] at hv
    exact hv
  have hs := (H.lift_iff f V ha).mpr (he ▸ ht)
  have hp : (f P).natDegree ≤ d*k := by
    change (P.comp W.P).natDegree ≤ d*k
    rw [natDegree_comp]
    exact Nat.mul_le_mul h W.first
  have hu : V.natDegree ≤ d*k := by
    have heq := (show Polynomial.C D.a = (D.a:ℤ[X]) from map_intCast Polynomial.C _)
    rw [← natDegree_C_mul (p := V) ha,heq,← hv,base,map_mul,map_intCast]
    exact natDegree_sub_le _ _ |>.trans (max_le
      (W.second.trans (Nat.le_mul_of_pos_left _ hd)) ((int_mul _ _).trans hp))
  refine ⟨V,hu,he,?_,?_,?_⟩
  · rw [he]
    exact hs
  · exact (natDegree_add_le _ _).trans (max_le ((int_mul _ _).trans hp) ((int_mul _ _).trans hu))
  rw [natDegree_comp]
  exact Nat.mul_le_mul hq W.first

end Frame.System.Chart

theorem Axes.decode (ha : D.a ≠ 0) {x y w u v b : ℤ}
    (he : D.project (x,y,w) = (u,b)) (hx : x = D.first u v) :
    y = D.second u v ∧ w = b := by
  have hu : D.across x y = u := congrArg Prod.fst he
  have hv := D.left x y
  rw [hu,hx] at hv
  have hd := mul_left_cancel₀ ha (add_left_cancel hv)
  have hy := D.right x y
  rw [hu,hx,hd] at hy
  exact ⟨hy.symm,congrArg Prod.snd he⟩

def Tracks (D : Axes) (P Q : ℤ[X]) (T : Finset ℤ) (E : Points) (z : ℤ × ℤ) :=
  z.1 ∈ T ∧ ∃ y w, (z.2,y,w) ∈ E ∧ D.project (z.2,y,w) = param P Q z.1

namespace Frame.System.Chart

variable (H : Chart J D P Q)

theorem tracks_valid (h : J.On E) (ha : D.a ≠ 0) {z : ℤ × ℤ} {T : Finset ℤ}
    (hz : Tracks D P Q T E z) : H.valid z := by
  obtain ⟨_,y,w,he,hh⟩ := hz
  exact H.above ha hh (h _ he)

theorem restore (ha : D.a ≠ 0) (h : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : 1 ≤ d) {T : Finset ℤ} (hi : Set.InjOn (param P Q) T)
    (ht : ∀ z ∈ U, Tracks D P Q T E z) (W : PlanarPiece U H.probes k) :
    ∃ R : Piece J.core J.left J.right E (d*k), R.nodes = W.nodes := by
  obtain ⟨V,_,he,hs,hy,hz⟩ := H.recover_piece ha h hq hd W
  let Y := D.second (P.comp W.P) V
  let Z := Q.comp W.P
  let Φ := param3 W.Q Y Z
  have hpt (t : ℤ) (ht' : t ∈ W.nodes) :
      W.P.eval t ∈ T ∧ Φ t ∈ E ∧ D.project (Φ t) = param P Q (W.P.eval t) := by
    obtain ⟨hu,y,w,hm,hj⟩ := ht _ (W.point t ht')
    change D.project (W.Q.eval t,y,w) = (P.eval (W.P.eval t),Q.eval (W.P.eval t)) at hj
    have hv : W.Q.eval t = D.first (P.eval (W.P.eval t)) (V.eval t) := by
      rw [he]
      simp only [Axes.first,eval_add,eval_mul,eval_intCast,eval_comp,Int.cast_id]
    obtain ⟨hr,hw⟩ := Axes.decode ha hj hv
    have hm' : Φ t = (W.Q.eval t,y,w) := by
      simp only [Φ,Y,Z,param3,Axes.second,eval_add,eval_mul,eval_intCast,eval_comp,
        Int.cast_id,hr,hw]
    rw [hm']
    exact ⟨hu,hm,hj⟩
  refine ⟨⟨W.Q,Y,Z,W.nodes,fun t ht' => (hpt t ht').2.1,?_,
    W.second.trans (Nat.le_mul_of_pos_left _ hd),hy,hz,hs.1,hs.2.1,hs.2.2⟩,rfl⟩
  intro t ht' u hu' heu
  change Φ t = Φ u at heu
  have htu := hi (hpt t ht').1 (hpt u hu').1
    ((hpt t ht').2.2.symm.trans ((congrArg D.project heu).trans (hpt u hu').2.2))
  exact W.inj ht' hu' (Prod.ext htu (congrArg Prod.fst heu))

end Frame.System.Chart

end BoxMoments.Periods
