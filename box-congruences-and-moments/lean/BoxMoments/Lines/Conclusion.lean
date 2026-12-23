module

public import BoxMoments.Lines.Size
public import BoxMoments.Incidence.Applications

/-!
# A linear piece or a planar parametrization along any usable ray

A linear piece solves all three original equations. The planar
parametrization solves the projected equations, and its chosen
preimages solve the original equations at the nodes only.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Lines

open Periods Patch Projection

variable {k : ℕ} {α : ℝ}

def Result (G k d : ℕ) (α β : ℝ) :=
  ∀ {J : Projection.System} {S : Size} {w : Triple} {E : Points}, J.N ≤ G^k →
    w ≠ 0 → J.Period w → S.radius w * (6*G) ≤ J.N →
    Box E S.X S.Y S.Z → J.On E → (G:ℝ)^α ≤ E.card →
    (∃ W : F J E, (G:ℝ)^(α/4) ≤ W.nodes.card) ∨
    ∃ (v : Triple) (l : ℕ) (D : Projection.Basis v) (R : J.Ray v),
      0 < l ∧ w = Projection.scale l v ∧
      S.width D.a * S.width D.b * G ≤ J.projected R.g ∧
      ∃ W : PlanarPiece (E.image D.project) (J.tests D R.g) d,
        (G:ℝ)^β ≤ W.nodes.card ∧
        (∀ n ∈ W.nodes, 0 < n ∧ n ≤ (J.projected R.g:ℤ)) ∧
        ∃ f : ℤ → Triple, Set.InjOn f W.nodes ∧
          ∀ n ∈ W.nodes, f n ∈ E ∧ D.project (f n) = param W.P W.Q n

theorem along (hi : IntegralSupply 3) (hk : 0 < k) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ G : ℕ in atTop, Result G k d α β := by
  obtain ⟨d,β,hd,hb,h⟩ := usable hi hk ha
  refine ⟨d,β,hd,hb,?_⟩
  filter_upwards [h,divisor hk ha,eventually_gt_atTop 0] with G hr hh hg
  intro J S w E hn hw hp hs he ho hc
  obtain ⟨v,l,D,R,hl,hv,hm,ht⟩ := hr hn hw hp hs he ho hc
  rcases ht with ⟨p,ht⟩ | ht
  · have hpos := lt_trans (show 0 < (G:ℝ)^(α/2) by positivity) ht
    obtain ⟨W,hW⟩ := fibre D p ho (Finset.card_pos.mp (Nat.cast_pos.mp hpos))
    exact .inl ⟨W,retain hg (hh _ J.pos hn) ht.le hW⟩
  exact .inr ⟨v,l,D,R,hl,hv,hm,ht⟩

theorem projection {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : PathGeometry.PlaneModels pairs)
    (hi : Incidence.Models pairs 3) (hk : 0 < k) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ G : ℕ in atTop, Result G k d α β :=
  along (Incidence.patches hv hp hi) hk ha

end BoxMoments.Lines
