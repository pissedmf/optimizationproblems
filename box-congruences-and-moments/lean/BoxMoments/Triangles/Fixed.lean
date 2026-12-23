module

public import BoxMoments.Triangles.Compress

/-!
# Excluding large fixed-coordinate fibres
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Triangle

open Patch Filter

variable {T : Triangle} {E : Points} {X Y Z m G k d : ℕ} {α β : ℝ}

structure Cost (T : Triangle) (X Y Z G : ℕ) : Prop where
  exists_price : ∃ m, 0 < m ∧ m ∣ T.M ∧ T.center.Price m ∧ X*Y*Z*G^4 ≤ m*T.L*T.R

theorem compressed_area (hx : T.L < X) (hy : T.R < Y) (hz : 0 < Z)
    (hg : 2 ≤ G) (hv : X*Y*Z*G^4 ≤ m*T.L*T.R) :
    (X/T.L+1)*(Y/T.R+1)*G^2 ≤ m := by
  have hf {x n : ℕ} (h : n < x) : (x/n+1)*n ≤ 2*x := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) h.le
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos T.hl T.hr)
  calc
    _ = (X/T.L+1)*T.L*((Y/T.R+1)*T.R)*G^2 := by ring
    _ ≤ 2*X*(2*Y)*G^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hf hx) (hf hy))
    _ ≤ G*X*(G*Y)*G^2 := by gcongr
    _ = X*Y*G^4 := by ring
    _ ≤ X*Y*Z*G^4 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hz)
    _ ≤ _ := hv.trans_eq (Nat.mul_assoc _ _ _)

theorem Compressed.lower (U : Compressed T E X Y)
    (W : PlanarPiece U.U [(T.center.scaled U.a U.b T.L T.R,T.M)] d)
    (hc : d < W.nodes.card) (hd : 1 ≤ d)
    (h : T.center.Price m) (hm : m ∣ T.M) :
    m ≤ (3*(d+1))^2*(X/T.L+1)*(Y/T.R+1) := by
  have he := W.equations
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,identity_dvd,Edge.at_scaled] at he
  have hp : 0 < W.P.natDegree :=
    moving (U.inj₁.comp W.inj W.point) hc hd
  have hq : 0 < W.Q.natDegree :=
    moving (U.inj₂.comp W.inj W.point) hc hd
  have ht := scaled_pair h hm T.hl T.hr T.ml T.mr hp hq he
  obtain ⟨B,hb,_,hl⟩ := span_pair hp hq W.first W.second hc
    (U.first.pull _ W.point) (U.second.pull _ W.point) ht
  exact (Nat.le_mul_of_pos_right _ (pow_pos hb _)).trans hl

theorem fixed_small (hr : Ready G k 2 d α β) (hd : 1 ≤ d)
    (hg : 3*(d+1) < G) (ht : ∀ u : ℕ, (G:ℝ)^β ≤ u → d < u)
    (ha : ∀ u : ℕ, (G:ℝ)^α ≤ u → 1 < u)
    (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z) (hv : T.Cost X Y Z G)
    (hf : Fixed E) : (E.card:ℝ) < (G:ℝ)^α := by
  by_contra! hc
  obtain ⟨U⟩ := hf.compressible hs (ha _ hc)
  obtain ⟨m,_,hm,hp,he⟩ := hv.exists_price
  have hl := compressed_area U.x U.y hs.z (by omega) he
  have hb := (Nat.le_mul_of_pos_right T.M T.hl).trans
    ((Nat.le_mul_of_pos_right _ T.hr).trans hn)
  have hk := (Nat.mul_le_mul_left ((X/T.L+1)*(Y/T.R+1))
    (show G ≤ G^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))).trans
      (hl.trans (Nat.le_of_dvd T.hm hm))
  obtain ⟨W,hw⟩ := hr hb (Nat.succ_pos _) (Nat.succ_pos _) hk U.first U.second U.batch
    (by rw [U.count]; exact hc)
  have h₀ := U.lower W (ht _ hw) hd hp hm
  apply (hl.trans h₀).not_gt
  rw [mul_comm _ (G^2),← mul_assoc]
  gcongr

def FixedBound (G k : ℕ) (α : ℝ) :=
  ∀ {T : Triangle} {E : Points} {X Y Z : ℕ},
    T.N ≤ G^k → T.Sites E X Y Z → T.Cost X Y Z G → FibreBound E three ((G:ℝ)^α)

theorem fixed_bound (h : IntegralSupply 2) (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G in atTop, FixedBound G k α := by
  obtain ⟨d,β,hd,hβ,hr⟩ := ready h hk ha
  filter_upwards [hr,card_threshold hβ d,card_threshold ha 1,eventually_gt_atTop (3*(d+1))]
    with G hG ht hu hg
  intro T E X Y Z hn hs hv a
  refine (fixed_small hG hd hg ht hu hn (hs.subset (Finset.filter_subset _ _)) hv ?_).le
  exact fun _ hx _ hy => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

end BoxMoments.Periods.Triangle
