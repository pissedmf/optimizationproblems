module

public import BoxMoments.Triples.Joint
public import BoxMoments.Combinatorics.Cap
public import BoxMoments.Analysis.Tiling

/-!
# Returning to arbitrary moduli and arbitrary lengths

The coefficient orders survive compression to their lcm. For a short
tile the full-volume cap is the lcm divided by the selected loss.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {H : Index → ℕ} {s : Index → Finset ℤ}
  {u : Index → ℤ} {A ε : ℝ} {m : Index → ℕ}

theorem short_at (hb : JointAt ε A) (hh : ∀ i, 0 < H i)
    (h : ∀ J, size H J ≤ modulus c J)
    (hv : volume H * loss (indices c) ≤ (modulus c univ : ℝ)) : ShortAt ε A q c H := by
  let Q := modulus c univ
  have hd : Q ∣ q := modulus_dvd _ _
  have : NeZero Q := ⟨(modulus_pos c univ).ne'⟩
  let d (i : Index) := Compress.coeff hd (c i)
  have ho (i : Index) : addOrderOf (c i) ∣ Q := dvd_lcm (mem_univ _)
  have hi : indices d = indices c := funext fun i => Compress.order hd (ho i)
  have hm : modulus d = modulus c := funext fun J => congrArg (fun f => J.lcm f) hi
  have hh' := hb Q d H (by rw [hm]) hh (by rw [hm]; exact h) (by rw [hi]; exact hv)
  intro u s hs w
  rw [Compress.mixed_eq hd ho (fun i _ h => (mem_units.mp (hs i h)).2) w]
  exact hh' _ _ (fun i => (hs i).trans (Pairing.units_project hd _ _)) w

def delta (H m : Index → ℕ) (L : ℝ) :=
  max (scale (sides H) m) (volume H * L / joint m univ)

theorem delta_mono (H m : Index → ℕ) {L L' : ℝ} (hl : L ≤ L') : delta H m L ≤ delta H m L' :=
  max_le_max le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (volume_nonneg _)) (Nat.cast_nonneg _))

theorem delta_one (H m : Index → ℕ) : delta H m 1 = scale (sides H) m := by
  rw [delta,volume,mul_one,max_eq_left (le_scale _ _ _)]

theorem cap (hm : ∀ i, 0 < m i) (hh : ∀ i, 0 < H i) :
    ∃ L, Feasible (sides H) (joint m) L ∧ vol L univ * loss m ≤ joint m univ ∧
      (∏ i, sides H i / L i) = delta H m (loss m) := by
  have hl := zero_lt_one.trans_le (loss_one m)
  have hc : 1 ≤ joint m univ / loss m :=
    (one_le_div hl).mpr ((loss_le_star m).trans (star_le hm))
  obtain ⟨L,hf,hv,he⟩ := allocate_cap hm (sides_ge_one hh) hc
  rw [div_div_eq_mul_div] at he
  exact ⟨L,hf,(le_div_iff₀ hl).mp hv,he⟩

theorem tiled (hb : JointAt ε A) (hA : 1 ≤ A) (he : 0 ≤ ε) (c : Index → ZMod q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i)) (w : Index → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) w ≤
      (27 * A) * volume H ^ ε * delta H (indices c) (loss (indices c)) * weightMass s w := by
  obtain ⟨L,hf,hv,hc⟩ := cap (m := indices c) (fun i => addOrderOf_pos _) hh
  have hwidth (J : Finset Index) : vol (sides (Tiles.width L)) J ≤ vol L J :=
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Tiles.width_le hf.lower _)
  have hJ (J : Finset Index) : size (Tiles.width L) J ≤ modulus c J := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [size_cast]
    exact (hwidth J).trans (hf.subset J)
  have hcap := (mul_le_mul_of_nonneg_right (hwidth univ) (zero_le_one.trans (loss_one _))).trans hv
  have ht := short_at hb (Tiles.width_pos hf.lower) hJ hcap
  have hm := Real.rpow_le_rpow (volume_nonneg (Tiles.width L))
    (volume_mono (Tiles.width_le_nat hf.lower hf.upper)) he
  have hk := zero_le_one.trans hA
  refine (Tiles.mixed_tile hs hf.lower hf.upper _ w
    (mul_nonneg hk (Real.rpow_nonneg (volume_nonneg H) ε)) ?_).trans_eq ?_
  · intro b t h
    exact (ht b t h w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hk) (weightMass_nonneg _ _))
  · rw [hc,Fintype.card_fin]
    ring

end BoxMoments.Triples
