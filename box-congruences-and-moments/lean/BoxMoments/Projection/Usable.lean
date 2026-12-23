module

public import BoxMoments.Projection.Ray

/-!
# Projection along a prescribed usable direction

This is the general direction form of Lemma 6.1 in the three-list
source. It keeps every parameter of the extracted piece and gives
an explicit interval of length at most the projected modulus.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Projection

open Periods Patch

variable {E : Points} {G d k : ℕ} {β α : ℝ} {J : System} {S : Size} {v w : Triple}

def Alternative (E : Points) (D : Basis v) (T : TestList) (M G d : ℕ) (α β : ℝ) :=
  (∃ p, (G:ℝ)^(α/2) < (E.filter (fun x => D.project x = p)).card) ∨
  ∃ W : PlanarPiece (E.image D.project) T d, (G:ℝ)^β ≤ W.nodes.card ∧
    (∀ n ∈ W.nodes, 0 < n ∧ n ≤ (M:ℤ)) ∧
    ∃ f : ℤ → Triple, Set.InjOn f W.nodes ∧
      ∀ n ∈ W.nodes, f n ∈ E ∧ D.project (f n) = param W.P W.Q n

theorem representatives (D : Basis v) {T : TestList}
    (W : PlanarPiece (E.image D.project) T d) :
    ∃ f : ℤ → Triple, Set.InjOn f W.nodes ∧
      ∀ n ∈ W.nodes, f n ∈ E ∧ D.project (f n) = param W.P W.Q n := by
  classical
  have h (n : ℤ) : ∃ x : Triple, n ∈ W.nodes → x ∈ E ∧ D.project x = param W.P W.Q n := by
    by_cases hn : n ∈ W.nodes
    · obtain ⟨x,hx⟩ := mem_image.mp (W.point n hn)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun hu => False.elim (hn hu)⟩
  choose f hf using h
  refine ⟨f,?_,hf⟩
  intro i hi j hj he
  apply W.inj hi hj
  rw [← (hf i hi).2,← (hf j hj).2,he]

theorem along (D : Basis v) (R : J.Ray v) (hr : Ready G k 3 d (α/2) β)
    (hg : 0 < G) (hn : J.N ≤ G^k) (ha : S.width D.a * S.width D.b * G ≤ J.projected R.g)
    (h : Box E S.X S.Y S.Z) (he : J.On E) (hc : (G:ℝ)^α ≤ E.card) :
    Alternative E D (J.tests D R.g) (J.projected R.g) G d α β := by
  rcases alternatives D.project hg hc with hl|hi
  · exact .inl hl
  right
  obtain ⟨hu,hv⟩ := S.widths_pos D
  obtain ⟨hx,hy⟩ := Size.image (S := S) D h
  have hh : J.projected R.g ≤ J.N := by
    rw [← R.account]
    exact Nat.le_mul_of_pos_left _ R.pos
  obtain ⟨W,hW⟩ := hr (hh.trans hn) hu hv ha hx hy (he.batch D R.period) hi
  obtain ⟨V,hV,hb,_⟩ := W.bounded hu hx hy
  have hm : max (S.width D.a) (S.width D.b) ≤ J.projected R.g :=
    (max_le (Nat.le_mul_of_pos_right _ hv) (Nat.le_mul_of_pos_left _ hu)).trans
      ((Nat.le_mul_of_pos_right _ hg).trans ha)
  exact ⟨V,hV.symm ▸ hW,fun n h => ⟨(hb n h).1,(hb n h).2.trans (Int.ofNat_le.mpr hm)⟩,
    representatives D V⟩

def Usable (G k d : ℕ) (α β : ℝ) :=
  ∀ {J : System} {S : Size} {w : Triple} {E : Points}, J.N ≤ G^k →
    w ≠ 0 → J.Period w → S.radius w * (6*G) ≤ J.N →
    Box E S.X S.Y S.Z → J.On E → (G:ℝ)^α ≤ E.card →
    ∃ (v : Triple) (l : ℕ) (D : Basis v) (R : J.Ray v), 0 < l ∧ w = scale l v ∧
      S.width D.a * S.width D.b * G ≤ J.projected R.g ∧
      Alternative E D (J.tests D R.g) (J.projected R.g) G d α β

theorem usable (hi : IntegralSupply 3) (hk : 0 < k) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ G : ℕ in atTop, Usable G k d α β := by
  obtain ⟨d,β,hd,hb,hr⟩ := ready hi hk (half_pos ha)
  refine ⟨d,β,hd,hb,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with G hp hg
  intro J S w E hn hw h ht he ho hc
  obtain ⟨v,l,hl,rfl,hv⟩ := complete hw
  obtain ⟨R⟩ := System.Ray.exists_of h hl
  obtain ⟨D,hD⟩ := S.choose hv
  have hm := R.area (S := S) (D := D) hl h ht hD
  exact ⟨v,l,D,R,hl,rfl,hm,along D R hp hg hn hm he ho hc⟩

end BoxMoments.Projection
