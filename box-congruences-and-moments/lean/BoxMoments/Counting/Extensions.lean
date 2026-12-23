module

public import BoxMoments.Polynomial.Embedding
public import BoxMoments.Combinatorics.Scale

/-!
# Products in arbitrary bases of a finite extension

One allocation of lengths on the factor index set serves all its
coordinate copies. This also handles the case of a product smaller
than the characteristic without introducing logarithms.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace BoxMoments.Blocks

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p : ℕ} [Fact p.Prime] [Field K] [Algebra (ZMod p) K]

omit [DecidableEq ι] [DecidableEq κ] in
theorem copies (L : ι → ℝ) : (∏ x : ι × κ, L x.1) = (∏ i, L i)^Fintype.card κ := by
  rw [Fintype.prod_prod_type]
  simp only [prod_const, card_univ, prod_pow]

theorem rescale {x : ℝ} (h : 0 ≤ x) (e : ℕ) :
    (max 1 x)^e = max 1 (x^e) := by
  rcases le_total x 1 with hx | hx
  · rw [max_eq_left hx, one_pow, max_eq_left (pow_le_one₀ h hx)]
  · rw [max_eq_right hx, max_eq_right (one_le_pow₀ hx)]

theorem count [Nonempty ι] [Nonempty κ] {d : ℕ} {ε A : ℝ}
    (h : Path.Tiled (window ι κ) d (ε / Fintype.card κ) A)
    (v : ι → Basis κ (ZMod p) K) {c : K} (hc : c ≠ 0)
    (H : ι → ℕ) (hH : ∀ i, 0 < H i)
    (a : ι × κ → ℤ) (E : Finset (ι × κ → ℤ))
    (he : E ⊆ sites a (fun x => H x.1))
    (hx : ∀ x ∈ E, product v x = c) :
    (E.card : ℝ) ≤ A * volume H ^ ε *
      max 1 (volume H ^ Fintype.card κ / (p : ℝ)^Fintype.card κ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨L, hl, heq⟩ := allocate_lcm (sides_ge_one hH) (fun _ => hp.pos)
  have hfit : ∏ i, L i ≤ (p : ℝ) := by
    have hu := hl.subset univ
    rwa [joint_const _ univ_nonempty] at hu
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht := h.bound p hp.one_lt (system (v i) v c) a (fun x => H x.1)
    (fun x => L x.1) (fun x => hl.lower x.1) (fun x => hl.upper x.1)
    (fits hl.lower hfit) E he (fun x hxe => good (v i) v hc x (hx x hxe) d)
  have hv : volume (fun x : ι × κ => H x.1) = volume H ^ Fintype.card κ :=
    copies (sides H)
  have hε : (volume H ^ Fintype.card κ) ^ (ε / Fintype.card κ) = volume H ^ ε := by
    rw [← Real.rpow_natCast_mul (volume_nonneg _), mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have he' : (∏ x : ι × κ, sides (fun y => H y.1) x / L x.1) =
      max 1 (volume H ^ Fintype.card κ / (p : ℝ)^Fintype.card κ) := by
    change (∏ x : ι × κ, sides H x.1 / L x.1) = _
    rw [copies (κ := κ) (fun i => sides H i / L i), heq, scale_const (sides_ge_one hH) hp.pos,
      ← show volume H = vol (sides H) univ from rfl,
      rescale (div_nonneg (volume_nonneg H) (Nat.cast_nonneg p)), div_pow]
  rwa [hv, hε, he'] at ht

end BoxMoments.Blocks
