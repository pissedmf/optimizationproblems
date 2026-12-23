module

public import BoxMoments.Separate.Product
public import BoxMoments.Pairing.Extraction
public import BoxMoments.Pairing.Blocks

/-!
# Extracting a patch in either reading

For each pair of occupied depths the input labels fix both classes
modulo their lcm. Only the first depth is supplied to extraction.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Separate

open Pairing Patch

variable {q H K D A : ℕ} [NeZero q] {γ ζ B : ℝ} {c d : ZMod q}

def Alternative (c d : ZMod q) (H K D A : ℕ) (B : ℝ) : Prop :=
  ∀ x y : ℤ, ∀ a b : ℕ, a ∣ q → ¬ Nonempty (Record c d H K a D A) →
    EstimateAt (units q x H) (units q y K) c d a b B

theorem alternatives (hb : IntegralSupply 2) (hg : 0 < γ) (hz : 0 < ζ) :
    ∃ D A N : ℕ, ∀ (q : ℕ) [NeZero q], N ≤ q →
      ∀ (c d : ZMod q) (H K : ℕ), Tile c d H K γ →
        Alternative c d H K D A (√((q : ℝ)^ζ)) := by
  obtain ⟨D,A,N,hN⟩ := extract hb hg hz
  refine ⟨D,A,N,?_⟩
  intro q inst hn c d H K tile x y a b ha hnone s hs t ht hi hj E he w v
  have st : State (units q x H) (units q y K) c d a 1 a s t E :=
    ⟨ha,by simp,hs,ht,hi.restrict (Nat.dvd_lcm_left _ _),hj.restrict (Nat.dvd_lcm_left _ _),he⟩
  obtain ⟨F,hf,hc,hr⟩ := hN q hn _ _ _ _ tile x y _ _ _ _ _ _ st
  have hF : F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨W⟩ := hc z hz
    obtain ⟨hz',hl⟩ := mem_filter.mp (he (hf hz))
    obtain ⟨hx,hy⟩ := mem_product.mp hz'
    exact hnone ⟨⟨z,(mem_units.mp (hs hx)).2,(mem_units.mp (ht hy)).2,hl,W⟩⟩
  rw [hF,sdiff_empty] at hr
  exact pair_count st.subset (by positivity) hr w v

theorem conflict (hf : Full c d) (hp : Alternative c d H K D A B)
    (hm : Alternative c (-d) H K D A B) (hvol : A^2*(H*K)*extra c d*2 < q) :
    BoxBound c d H K (overhead q * B^2) := by
  intro x y s hs t ht w v
  refine colour_split c d w v ?_
  intro t' ht' hun
  refine all_cells ?_
  intro a b he
  have hu i hi := (mem_units.mp (hs (show i ∈ s from hi))).2
  have hv j hj := (mem_units.mp (ht (ht' (show j ∈ t' from hj)))).2
  have hg := shared (primitive hf hu hv) hun he
  have ho := classData_of_cell hf hu hv he
  by_cases h : Nonempty (Record c d H K a D A)
  · have h' : ¬ Nonempty (Record c (-d) H K b D A) :=
      fun ⟨S⟩ => hvol.not_ge (volume h.some S hf hg)
    exact (hm x y b a ho.right h').flip_le hf hs (ht'.trans ht) hu hv he w v
  exact (hp x y a b ho.left h).cell_le hf hs (ht'.trans ht) hu hv he w v

end BoxMoments.Separate
