module

public import BoxMoments.Arithmetic.Conductor
public import BoxMoments.Combinatorics.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Translated integer boxes and real allocations

Every tile has the same integral side lengths, including a possible
overhang at the right edge. We always intersect with the old set of sites.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integer side lengths viewed as real lengths. -/
def sides (H : ι → ℕ) (i : ι) : ℝ := H i

/-- Box volume, in the real numbers. -/
def volume (H : ι → ℕ) := vol (sides H) univ

/-- The actual integer tuples, without collapsing equal residues. -/
def sites (a : ι → ℤ) (H : ι → ℕ) := box (fun i => interval (a i) (H i))

@[simp] theorem mem_sites {a x : ι → ℤ} {H : ι → ℕ} :
    x ∈ sites a H ↔ ∀ i, x i ∈ interval (a i) (H i) := mem_box

theorem sites_card (a : ι → ℤ) (H : ι → ℕ) :
    ((sites a H).card : ℝ) = volume H := by
  simp [sites, card_box, volume, sides, vol]

omit [Fintype ι] [DecidableEq ι] in
theorem sides_ge_one {H : ι → ℕ} (hH : ∀ i, 0 < H i) (i : ι) : 1 ≤ sides H i := by
  unfold sides
  exact_mod_cast (show 1 ≤ H i from hH i)

omit [DecidableEq ι] in
theorem volume_ge_one {H : ι → ℕ} (hH : ∀ i, 0 < H i) : 1 ≤ volume H :=
  vol_one_le (sides_ge_one hH) _

omit [DecidableEq ι] in
theorem volume_nonneg (H : ι → ℕ) : 0 ≤ volume H :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

omit [DecidableEq ι] in
theorem volume_mono {H K : ι → ℕ} (h : ∀ i, H i ≤ K i) : volume H ≤ volume K :=
  prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (h i))

omit [Fintype ι] in
theorem prod_rpow (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hf i) (prod_nonneg fun j _ => hf j), ih]

namespace Tiles

def width (L : ι → ℝ) (i : ι) := ⌊L i⌋₊

def index (H U : ι → ℕ) := box (fun i => range (H i ⌈/⌉ U i))

def start (a : ι → ℤ) (U b : ι → ℕ) (i : ι) : ℤ := a i + (U i * b i : ℕ)

omit [DecidableEq ι] [Fintype ι] in
theorem width_pos {L : ι → ℝ} (h : ∀ i, 1 ≤ L i) (i : ι) : 0 < width L i :=
  Nat.floor_pos.mpr (h i)

omit [DecidableEq ι] [Fintype ι] in
theorem width_le {L : ι → ℝ} (h : ∀ i, 1 ≤ L i) (i : ι) : sides (width L) i ≤ L i :=
  Nat.floor_le (zero_le_one.trans (h i))

omit [DecidableEq ι] [Fintype ι] in
theorem width_le_nat {H : ι → ℕ} {L : ι → ℝ} (h : ∀ i, 1 ≤ L i)
    (hH : ∀ i, L i ≤ sides H i) (i : ι) : width L i ≤ H i :=
  Nat.cast_le (α := ℝ) |>.mp ((width_le h i).trans (hH i))

theorem cover {a x : ι → ℤ} {H U : ι → ℕ} (hu : ∀ i, 0 < U i)
    (hx : x ∈ sites a H) : ∃ b ∈ index H U, x ∈ sites (start a U b) U := by
  let z (i : ι) := (x i - a i - 1).toNat
  let b (i : ι) := z i / U i
  refine ⟨b, mem_box.mpr ?_, mem_sites.mpr ?_⟩
  · intro i
    have hi := mem_interval.mp (mem_sites.mp hx i)
    have hz : z i < H i := by unfold z; omega
    rw [mem_range, show b i = z i / U i from rfl, Nat.div_lt_iff_lt_mul (hu i), mul_comm]
    exact hz.trans_le ((ceilDiv_le_iff_le_mul (hu i)).mp le_rfl)
  · intro i
    have hi := mem_interval.mp (mem_sites.mp hx i)
    have hz := Nat.mod_add_div (z i) (U i)
    have hm := Nat.mod_lt (z i) (hu i)
    have he : (z i : ℤ) = x i - a i - 1 := by unfold z; omega
    rw [mem_interval, start]
    unfold b
    omega

theorem count_one {H : ℕ} {L : ℝ} (hL : 1 ≤ L) (hH : L ≤ H) :
    ((H ⌈/⌉ ⌊L⌋₊ : ℕ) : ℝ) ≤ 3 * ((H : ℝ) / L) := by
  let F := ⌊L⌋₊
  have hF : 1 ≤ (F : ℝ) := by exact_mod_cast (show 1 ≤ F from Nat.floor_pos.mpr hL)
  have hf : 0 < (F : ℝ) := zero_lt_one.trans_le hF
  have hceil : (H ⌈/⌉ F) * F ≤ H + F := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hc : ((H ⌈/⌉ F : ℕ) : ℝ) * F ≤ (H : ℝ) + F := by exact_mod_cast hceil
  have ht : L ≤ 2 * F := by
    have he : L < (F : ℝ) + 1 := Nat.lt_floor_add_one L
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (zero_lt_one.trans_le hL)]
  apply le_of_mul_le_mul_right _ hf
  have h1 := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hL)
  have h2 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H)
  have h3 := mul_le_mul_of_nonneg_left hH hf.le
  change ((H ⌈/⌉ F : ℕ) : ℝ) * L * F ≤ 3 * H * F
  nlinarith only [h1, h2, h3]

theorem count {H : ι → ℕ} {L : ι → ℝ} (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) :
    ((index H (width L)).card : ℝ) ≤ 3 ^ Fintype.card ι * ∏ i, sides H i / L i := by
  rw [index, card_box, Nat.cast_prod]
  simp only [card_range]
  have ht := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (H i ⌈/⌉ width L i))
    (fun i _ => count_one (H := H i) (hl i) (hh i))
  simpa only [prod_mul_distrib, prod_const, card_univ, sides] using ht

/-- The count bound is required only for subsets of the original sites. -/
theorem transfer {a : ι → ℤ} {H : ι → ℕ} {L : ι → ℝ} {E : Finset (ι → ℤ)}
    (he : E ⊆ sites a H) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ a' : ι → ℤ, ∀ S ⊆ E, S ⊆ sites a' (width L) → (S.card : ℝ) ≤ B) :
    (E.card : ℝ) ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / L i) * B := by
  let t := index H (width L)
  let family (b : ι → ℕ) := E ∩ sites (start a (width L) b) (width L)
  have hc : E ⊆ t.biUnion family := by
    intro x hx
    obtain ⟨b, hbt, hxb⟩ := cover (width_pos hl) (he hx)
    exact mem_biUnion.mpr ⟨b, hbt, mem_inter.mpr ⟨hx, hxb⟩⟩
  calc
    _ ≤ ∑ b ∈ t, ((family b).card : ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ ∑ _b ∈ t, B := sum_le_sum fun _ _ => h _ _ inter_subset_left inter_subset_right
    _ = (t.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (count hl hh) hb

end Tiles

end BoxMoments
