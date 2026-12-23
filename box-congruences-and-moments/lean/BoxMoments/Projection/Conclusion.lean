module

public import BoxMoments.Projection.Fourth
public import BoxMoments.TriangleMoment.Small
public import BoxMoments.EdgeWidths.Deeper
public import BoxMoments.Incidence.Applications

/-!
# The fourth projection on a strict fifth-power tile

No depth pattern is specified in advance. The conclusion stops at
the projected piece and makes no claim to lift that piece.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Projection

open Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {D : Layout} {q : ℕ} [NeZero q] {c : Index → ZMod q}
  {s : Index → Finset ℤ} {N : Powers} {e : Copies}

theorem positive (h : Collision s c e) (hm : N.Orders D (indices c))
    (hq : q = N.Q) (ho : N.Odd) (hc : Conflict N c e) :
    ∃ u, 0 < u ∧ HasDepth c e N.p N.a u := by
  obtain ⟨t,hl,hr⟩ := h.select hm hq ho.2.1 ho.2.2
  have he : columns c e N.p t ≠ N.a := fun hh => hc t ⟨hh,hl,hr⟩
  have hb := depth_order N.p (Triples.read c e t)
  rw [(hm.edge hq).total] at hb
  refine ⟨N.a - columns c e N.p t,?_,t,rfl⟩
  unfold columns at *
  omega

open TriangleMoment in
def Strict (γ α β : ℝ) (d q : ℕ) :=
  ∀ [NeZero q] (c : Index → ZMod q) (N : Powers) (D : Layout) (H : Index → ℕ)
    (z : Index → ℤ) (s : Index → Finset ℤ) (e : Copies),
    N.Orders D (indices c) → q = N.Q → Five N → (∀ i, 0 < H i) →
    (∀ i, H i ≤ indices c i) → Margin H γ q → (∀ i, s i ⊆ units q (z i) (H i)) →
    Uniform c s → e ∈ equalPairs (box s) (part c univ) → Conflict N c e →
    Conclusion N D s c e H (auxiliary γ q) d α β

variable {γ α : ℝ}

open TriangleMoment in
theorem strict (hi : IntegralSupply 3) (hg : 0 < γ) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ q : ℕ in atTop, Strict γ α β d q := by
  obtain ⟨k,hk,hpow⟩ := power hg
  obtain ⟨d,β,hd,hb,hh⟩ := ready hi hk (half_pos ha)
  refine ⟨d,β,hd,hb,?_⟩
  filter_upwards [(aux_atTop hg).eventually hh,(aux_atTop hg).eventually (eventually_ge_atTop 3),
    room hg,eventually_ge_atTop 1] with q hr hG hu hq
  intro inst c N D H z s e hm he hf hH hw hv hs hc he' hn
  have h : Collision s c e := ⟨hc,on_units hs,he'⟩
  obtain ⟨u,hu',h₁⟩ := positive h hm he hf.1 hn
  obtain ⟨v,hv',h₂⟩ := positive h hm.turn.turn (he.trans (N.turn.turn_Q.trans N.turn_Q).symm)
    hf.turn.turn.1 (fun t ht => hn t ⟨ht.2.2,ht.1,ht.2.1⟩)
  obtain ⟨w,hw',h₃⟩ := positive h hm.turn (he.trans N.turn_Q.symm)
    hf.turn.1 (fun t ht => hn t ⟨ht.2.1,ht.2.2,ht.1⟩)
  have hvH : size H univ ≤ N.Q := by
    rw [← he]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [size_cast]
    exact hv.volume_le hq hg
  exact Projection.fifth hr hG hm he hf (hpow q hq) hH (capacities hm hH hw hvH)
    (hv.strict hu) hs h hn hu' hv' hw' h₁ h₂ h₃

theorem fourth_projection {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : PathGeometry.PlaneModels pairs)
    (hi : Incidence.Models pairs 3) (hg : 0 < γ) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ q : ℕ in atTop, Strict γ α β d q :=
  strict (Incidence.patches hv hp hi) hg ha

end BoxMoments.Projection
