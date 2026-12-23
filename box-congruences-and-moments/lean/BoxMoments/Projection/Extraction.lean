module

public import BoxMoments.Projection.Bound

/-!
# A large integral line or a planar curve

The only counting input in this last step is the integral patch lemma
for degree and test count at most three.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Projection

open Periods Patch

variable {E : Points} {G k d : ℕ} {α β : ℝ}

theorem alternatives (f : Triple → ℤ × ℤ) (hg : 0 < G) (hc : (G:ℝ)^α ≤ E.card) :
    (∃ p, (G:ℝ)^(α/2) < (E.filter (fun x => f x = p)).card) ∨
      (G:ℝ)^(α/2) ≤ (E.image f).card := by
  by_cases h : ∃ p, (G:ℝ)^(α/2) < (E.filter (fun x => f x = p)).card
  · exact .inl h
  push Not at h
  right
  have he : (E.card:ℝ) ≤ (E.image f).card*(G:ℝ)^(α/2) := by
    rw [card_eq_sum_card_image f E,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun p _ => h p)
  apply le_of_mul_le_mul_right _ (show 0 < (G:ℝ)^(α/2) by positivity)
  rw [← Real.rpow_add (by positivity),add_halves]
  exact hc.trans he

namespace System

variable {J : System} {S : Size}

def Outcome (J : System) (S : Size) (E : Points) (G d : ℕ) (α β : ℝ) :=
  ∃ Q : QuotientData J S, S.width Q.D.a * S.width Q.D.b * G ≤ J.projected Q.g ∧
    ((∃ p, (G:ℝ)^(α/2) < (E.filter (fun x => Q.D.project x = p)).card) ∨
      ∃ W : PlanarPiece (E.image Q.D.project) (J.tests Q.D Q.g) d,
        (G:ℝ)^β ≤ W.nodes.card)

theorem extract (hp : Ready G k 3 d (α/2) β) (hg : 0 < G)
    (hn : J.N ≤ G^k) (hm : J.K*S.volume^2*(6*G)^3 ≤ J.N^2)
    (h : Box E S.X S.Y S.Z) (he : J.On E) (hc : (G:ℝ)^α ≤ E.card) :
    J.Outcome S E G d α β := by
  obtain ⟨Q⟩ := J.reduce S
  refine ⟨Q,Q.small hm,?_⟩
  rcases alternatives Q.D.project hg hc with hl|hr
  · exact .inl hl
  obtain ⟨hu,hv⟩ := S.widths_pos Q.D
  obtain ⟨hx,hy⟩ := Size.image (S := S) Q.D h
  exact .inr (hp (Q.projected_le.trans hn) hu hv (Q.small hm) hx hy
    (he.batch Q.D Q.minimum.period) hr)

theorem uniform (h : IntegralSupply 3) (hk : 0 < k) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧
      ∀ᶠ G : ℕ in atTop, ∀ (J : System) (S : Size) (E : Points),
        J.N ≤ G^k → J.K*S.volume^2*(6*G)^3 ≤ J.N^2 →
        Box E S.X S.Y S.Z → J.On E → (G:ℝ)^α ≤ E.card → J.Outcome S E G d α β := by
  obtain ⟨d,β,hd,hb,hp⟩ := ready h hk (half_pos ha)
  refine ⟨d,β,hd,hb,?_⟩
  filter_upwards [hp,eventually_gt_atTop 0] with G hr hg
  exact fun _ _ _ => extract hr hg

end System

end BoxMoments.Projection
