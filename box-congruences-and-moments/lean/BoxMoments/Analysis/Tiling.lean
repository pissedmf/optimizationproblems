module

public import BoxMoments.Analysis.Profile
public import BoxMoments.Counting.Tiles

/-!
# Tiling a mixed moment

Product pieces are obtained by integer division. The Cauchy loss is
the number of occupied product pieces and uses the original weights.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Tiles

variable {ι : Type*} {q : ℕ} [NeZero q]

def block (a : ℤ) (U : ℕ) (x : ℤ) := (x-a-1).toNat / U

theorem block_spec {H U : ℕ} {a x : ℤ} (hu : 0 < U) (hx : x ∈ interval a H) :
    block a U x ∈ range (H ⌈/⌉ U) ∧ x ∈ interval (a + (U * block a U x : ℕ)) U := by
  rw [mem_interval] at hx
  let z := (x-a-1).toNat
  have hz : z < H := by unfold z; omega
  constructor
  · rw [mem_range, block, Nat.div_lt_iff_lt_mul hu, mul_comm]
    exact hz.trans_le ((ceilDiv_le_iff_le_mul hu).mp le_rfl)
  · have he : (z : ℤ) = x-a-1 := by unfold z; omega
    have h := Nat.mod_add_div z U
    have h' := Nat.mod_lt z hu
    change x ∈ interval (a + (U * (z/U) : ℕ)) U
    rw [mem_interval]
    omega

variable [Fintype ι] [DecidableEq ι] {s : ι → Finset ℤ}
  {H : ι → ℕ} {a : ι → ℤ} {L : ι → ℝ} {K : ℝ}

theorem mixed_tile (hs : ∀ i, s i ⊆ units q (a i) (H i))
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    (z : ι → ℤ → ZMod q) (w : ι → ℤ → ℂ) (hk : 0 ≤ K)
    (h : ∀ b : ι → ℤ, ∀ t : ι → Finset ℤ,
      (∀ i, t i ⊆ units q (b i) (width L i)) → mixed t z w ≤ K * weightMass t w) :
    mixed s z w ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / L i) * K * weightMass s w := by
  let l (i : ι) := block (a i) (width L i)
  have hmem (i : ι) (x : ℤ) (hx : x ∈ s i) :=
    block_spec (width_pos hl i) (mem_units.mp (hs i hx)).1
  have hle : box (labels s l) ⊆ index H (width L) := by
    intro b hb
    refine mem_box.mpr fun i => ?_
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_box.mp hb i)
    rw [← he]
    exact (hmem i x hx).1
  have hsub (b : ι → ℕ) (i : ι) :
      piece s l b i ⊆ units q (start a (width L) b i) (width L i) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_piece.mp hx
    rw [start,← he]
    exact mem_units.mpr ⟨(hmem i _ hx).2,(mem_units.mp (hs i hx)).2⟩
  refine (mixed_combine s z w l (fun b _ => h _ _ (hsub b))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans (count hl hh)) hk)
    (prod_nonneg fun _ _ => mass_nonneg _ _)

end BoxMoments.Tiles
