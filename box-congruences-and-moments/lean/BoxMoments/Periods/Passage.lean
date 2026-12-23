module

public import BoxMoments.Periods.Route

/-!
# Two planar extractions in the wide case

The width estimates involve no choice of a second independent
period. The first extraction is on the quotient by the primitive
direction. The second is on the integer parameter and the original
first coordinate.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Frame

open Patch Filter

variable {S : Frame} {J : System S} {X Y Z G d k n : ℕ} {D : Axes} {E : Points}
  {α β δ θ : ℝ}

theorem Route.passage (route : S.Route D X Y Z (G^2))
    (h₁ : Ready G k 3 d (α/2) β) (h₂ : Ready G k (4+2*d) n (β/2) δ)
    (hd : 1 ≤ d) (hg : 3*(d+1) ≤ G) (hn : S.N ≤ G^k)
    (ht : ∀ m : ℕ, (G:ℝ)^β ≤ m → d < m)
    (hu : ∀ m : ℕ, (G:ℝ)^β ≤ ↑(2*m) → (G:ℝ)^(β/2) ≤ m)
    (hθ : θ ≤ α/2) (hβ : θ < β) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hb : Box E X Y Z) (he : J.On E)
    (hc : (G:ℝ)^α ≤ E.card) (hf : FibreBound E three ((G:ℝ)^θ)) :
    ∃ R : Piece J.core J.left J.right E (d*n), (G:ℝ)^δ ≤ R.nodes.card := by
  have hp : 0 < G := by omega
  have hr : (1:ℝ) < G := by exact_mod_cast (show 1 < G by omega)
  obtain ⟨hm,hl,ha,hv⟩ := route.costs hy hz hg
  obtain ⟨h₀,h₃⟩ := hb.projection route.first
  have hpj := hf.large_image D.project (g := Prod.snd) (fun _ _ => rfl) hp hc
  have hsize := (Real.rpow_le_rpow_of_exponent_le hr.le
    (show α/2 ≤ α-θ by linarith)).trans hpj
  have hpos : 0 < D.a.natAbs*Y+D.b.natAbs*X :=
    Nat.add_pos_left (Nat.mul_pos (Int.natAbs_pos.mpr route.first) hy) _
  obtain ⟨W,hw⟩ := h₁ (hm.trans hn) hpos hz ha h₀ h₃ (J.project_batch D he) hsize
  obtain ⟨H⟩ := (J.onChart D W).exists
  have hs := span hb route.first W hf
    ((Real.rpow_lt_rpow_of_exponent_lt hr hβ).trans_le hw) (ht _ hw)
  obtain ⟨ht₁,ht₂⟩ := track_width (D := D) (P := W.P) (Q := W.Q) hb hs
  obtain ⟨V,hsub,hcard,huni⟩ := H.half (trackSet E D W.P W.Q W.nodes)
  have hv' := hu V.card (hw.trans (Nat.cast_le.mpr ((track_size W).trans hcard)))
  have ht' := fun z hz => tracked (show z ∈ trackSet E D W.P W.Q W.nodes from hsub hz)
  have hbatch := H.batch route.first hd W.first W.second
    (fun z hz => H.tracks_valid he route.first (ht' z hz)) huni
  obtain ⟨W',hw'⟩ := h₂ (hl.trans hn) (by positivity) hx hv (ht₁.subset hsub)
    (ht₂.subset hsub) hbatch hv'
  obtain ⟨R,hr'⟩ := H.restore route.first W.first W.second hd W.inj ht' W'
  exact ⟨R,hr'.symm ▸ hw'⟩

end BoxMoments.Periods.Frame
