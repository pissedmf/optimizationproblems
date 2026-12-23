module

public import BoxMoments.Cycles.Region

/-!
# The profile estimate inside one choice of the six labels
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset Triples Adelic Reductions Periods CubeRatios

structure Supply (G k : ℕ) (H : Index → ℕ) (K : ℝ) : Prop where
  pos : ∀ i, 0 < H i
  lists : ∃ ε A : ℝ, 0 ≤ ε ∧ 1 ≤ A ∧ PairsAt ε A ∧ A * volume H ^ ε ≤ K^2
  patches : ∃ d α, Ready G k d α ∧ (G:ℝ)^α ≤ K

variable {D : Layout} {g : Grid} {q G k : ℕ} [NeZero q] {c : Index → ZMod q}
  {s : Index → Finset ℤ} {E : Finset Point} {H : Index → ℕ} {u : Index → ℤ}
  {K : ℝ} {A : Triple → Prop}

theorem Supply.nonneg (h : Supply G k H K) : 0 ≤ K := by
  obtain ⟨_,_,_,hh⟩ := h.patches
  exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hh

theorem Layout.norm_mass (D : Layout) (s : Index → Finset ℤ) (w : Index → ℤ → ℂ) :
    √(weightMass s w) = twoNorm (s D.i) (w D.i) *
      (twoNorm (s D.j) (w D.j) * twoNorm (s D.k) (w D.k)) := by
  rw [weightMass,D.prod,mul_assoc,Real.sqrt_mul (mass_nonneg _ _),
    Real.sqrt_mul (mass_nonneg _ _)]
  rfl

theorem Layout.estimate (ha : D.Allowed g H G A) (hh : Supply G k H K)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hf : g.Fits (c D.i) (c D.j) (c D.k)) (hn : g.size ≤ G^k)
    (hc : g.Classes (E.image D.tuple)) (he : E ⊆ box s)
    (ht : ∀ x ∈ E, Layout.targetTest c A x) (w : Index → ℤ → ℂ) :
    profNorm E (part c univ) (tensor w) ≤ K * √(weightMass s w) := by
  rcases ha with hl|⟨X,Y,Z,hl,hr⟩
  · obtain ⟨i,hi⟩ := hl.fixed hs he hc
    obtain ⟨ε,B,hε,hB,hp,hk⟩ := hh.lists
    exact Cycles.fixed_bound hh.pos hs he h hi hε hB hp hh.nonneg hk w
  obtain ⟨d,α,hu,hk⟩ := hh.patches
  have hb := hl.region hh.pos hs he hc
  refine (D.project E c w).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
  rw [D.norm_mass]
  refine hr.profile hu hn hb hf ?_ ?_ (D.subset he) _ _ _
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' := on_units hs y (he hy)
    exact ⟨hy' D.i,hy' D.j,hy' D.k⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [← D.total]
  exact ht y hy

end BoxMoments.Cycles
