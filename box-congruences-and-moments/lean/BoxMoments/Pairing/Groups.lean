module

public import BoxMoments.Pairing.Area

/-!
# Combining finite covers and matching residue classes
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q h r : ℕ} {E F : Points} {G B L M : ℝ}

theorem cover_split {ι : Type*} [DecidableEq ι] (l : (ℤ × ℤ) → ι)
    (hl : ((E.image l).card : ℝ) ≤ L) (hm : 0 ≤ M)
    (hb : ∀ i ∈ E.image l, ∃ U : Finset Points, (U.card : ℝ) ≤ M ∧
      fibre E l i ⊆ U.biUnion id ∧ ∀ Z ∈ U, Z ⊆ fibre E l i ∧ Advances q h G B Z) :
    ∃ U : Finset Points, (U.card : ℝ) ≤ L*M ∧ E ⊆ U.biUnion id ∧
      ∀ Z ∈ U, Z ⊆ E ∧ Advances q h G B Z := by
  classical
  choose! U hu hcov hall using hb
  refine ⟨(E.image l).biUnion U,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ hu).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hl hm
  · intro e he
    have hi := mem_image_of_mem l he
    obtain ⟨Z,hZ,hz⟩ := mem_biUnion.mp (hcov (l e) hi (mem_filter.mpr ⟨he,rfl⟩))
    exact mem_biUnion.mpr ⟨Z,mem_biUnion.mpr ⟨_,hi,hZ⟩,hz⟩
  · intro Z hZ
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hZ
    exact ⟨(hall i hi _ hz).1.trans (filter_subset _ _),(hall i hi _ hz).2⟩

def ResidueMatch (r : ℕ) (x y : ℤ × ℤ) :=
  ((r : ℤ) ∣ y.1-x.1 ↔ (r : ℤ) ∣ y.2-x.2)

theorem sparse_of_match (hb : 1 ≤ B) (h : ∀ x ∈ E, ∀ y ∈ E, ResidueMatch r x y) :
    Sparse E (residue r) (residue r) B := by
  let I := E.image (Prod.map (residue r) (residue r))
  have ht : ∀ i ∈ I, ∀ j ∈ I, i.1 = j.1 ↔ i.2 = j.2 := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    change ((x.1 : ZMod r) = y.1 ↔ (x.2 : ZMod r) = y.2)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact h x hx y hy
  have h1 : Set.InjOn Prod.fst I := fun i hi j hj he => Prod.ext he ((ht i hi j hj).mp he)
  have h2 : Set.InjOn Prod.snd I := fun i hi j hj he => Prod.ext ((ht i hi j hj).mpr he) he
  exact ⟨fun i => (matching_degree h1 i).trans (Nat.floor_pos.mpr hb),
    fun i => (matching_degree h2 i).trans (Nat.floor_pos.mpr hb)⟩

theorem by_matching {ι : Type*} [DecidableEq ι] (l : (ℤ × ℤ) → ι)
    (hl : ((E.image l).card : ℝ) ≤ L) (hb : 1 ≤ B)
    (hr : r ∣ q) (hh : h ∣ r) (hg : h * G ≤ (r : ℝ))
    (hm : ∀ x ∈ E, ∀ y ∈ E, l x = l y → ResidueMatch r x y) :
    ∃ U : Finset Points, (U.card : ℝ) ≤ L ∧ E ⊆ U.biUnion id ∧
      ∀ Z ∈ U, Z ⊆ E ∧ Advances q h G B Z := by
  refine ⟨(E.image l).image (fibre E l), (Nat.cast_le.mpr card_image_le).trans hl,?_,?_⟩
  · intro e he
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem l he),mem_filter.mpr ⟨he,rfl⟩⟩
  · intro Z hZ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hZ
    refine ⟨filter_subset _ _,r,hr,hh,hg,sparse_of_match hb ?_⟩
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    exact hm x hx y hy (he.trans he'.symm)

end BoxMoments.Pairing
