module

public import BoxMoments.TriangleMoment.Strict
public import BoxMoments.Triples.Tiling

/-!
# Tiling with one optional reduction in total volume
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {H : Index → ℕ} {z : Index → ℤ} {R K : ℝ}

theorem tile (hq : modulus c univ = q) (hh : ∀ i, 0 < H i)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (w : Index → ℤ → ℂ)
    (hr : 1 ≤ R) (hr' : R ≤ q) (hk : 0 ≤ K)
    (ht : ∀ (T : Index → ℕ), (∀ i, 0 < T i) → (∀ i, T i ≤ H i) →
      (∀ J, size T J ≤ modulus c J) → volume T * R ≤ q →
      ∀ (b : Index → ℤ) (V : Index → Finset ℤ), (∀ i, V i ⊆ units q (b i) (T i)) →
        mixed V (fun i => reciprocal (c i)) w ≤ K * weightMass V w) :
    mixed s (fun i => reciprocal (c i)) w ≤
      27 * K * R * scale (sides H) (indices c) * weightMass s w := by
  have hR := zero_lt_one.trans_le hr
  obtain ⟨L,hf,hv,he⟩ := allocate_cap (m := indices c) (fun i => addOrderOf_pos _)
    (sides_ge_one hh) ((one_le_div hR).mpr hr')
  have hwidth (J : Finset Index) : vol (sides (Tiles.width L)) J ≤ vol L J :=
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Tiles.width_le hf.lower _)
  have hJ (J : Finset Index) : size (Tiles.width L) J ≤ modulus c J := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [size_cast]
    exact (hwidth J).trans (hf.subset J)
  have hu := ht (Tiles.width L) (Tiles.width_pos hf.lower) (Tiles.width_le_nat hf.lower hf.upper)
    hJ ((le_div_iff₀ hR).mp ((hwidth univ).trans hv))
  have hm : (∏ i, sides H i / L i) ≤ scale (sides H) (indices c) * R := by
    rw [he,div_div_eq_mul_div,← div_mul_eq_mul_div]
    refine max_le (le_mul_of_one_le_right (zero_le_one.trans (scale_ge_one _ _)) hr) ?_
    have hq' : joint (indices c) univ = q := congrArg Nat.cast hq
    exact mul_le_mul_of_nonneg_right (by rw [← hq']; exact le_scale _ _ _) hR.le
  refine (Tiles.mixed_tile hs hf.lower hf.upper _ w hk hu).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (weightMass_nonneg _ _)
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ 3^3 by norm_num)) hk).trans_eq (by ring)

end BoxMoments.TriangleMoment
