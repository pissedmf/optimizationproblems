module

public import BoxMoments.Triples.Cells

/-!
# Applying the two-list theorem inside the three-list estimate
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.Pairing

namespace BoxMoments.Triples

variable {q d t D : ℕ} [NeZero q] {s : Index → Finset ℤ} {H : Index → ℕ}
  {u : Index → ℤ} {c : Index → ZMod q} {E : Finset Point} {i j k : Index} {A ε : ℝ}

theorem pair_exists (k : Index) : ∃ i j : Index, i ≠ j ∧ others k = {i,j} := by
  revert k
  decide

def group (i j k : Index) (x : Point) := ((x i,x j),x k)

theorem group_inj (hij : i ≠ j) (he : others k = {i,j}) : Function.Injective (group i j k) := by
  have hi : i ≠ k := other_mem.mp (by rw [he]; simp)
  have hj : j ≠ k := other_mem.mp (by rw [he]; simp)
  intro x y h
  obtain ⟨hh,hk⟩ := Prod.mk.inj h
  obtain ⟨hl,hr⟩ := Prod.mk.inj hh
  funext l
  rcases exhausted i j k hij hi hj l with rfl|rfl|rfl
  · exact hl
  · exact hr
  · exact hk

theorem prod_three {R : Type*} [CommMonoid R] (hij : i ≠ j)
    (he : others k = {i,j}) (f : Index → R) : (∏ i, f i) = f i * f j * f k := by
  rw [← prod_erase_mul _ f (mem_univ k),← others,he,prod_insert (by simp [hij]),prod_singleton]

omit [NeZero q] in
theorem split_pair (hij : i ≠ j) (he : others k = {i,j}) (c : Index → ZMod q) (x : Point) :
    part c (others k) x =
      target (reciprocal (c i)) (reciprocal (c j)) (x i,x j) := by
  rw [part,he,sum_insert (by simp [hij]),sum_singleton]
  rfl

def occupied (E : Finset Point) (c : Index → ZMod q) (k : Index) :=
  E.image (fun x => (part c (others k) x,x k))

theorem grouped (hij : i ≠ j) (he : others k = {i,j}) (hE : E ⊆ box s)
    (c : Index → ZMod q) (w : Index → ℤ → ℂ) :
    profNorm E (part c univ) (tensor w) ≤ profNorm (occupied E c k) (merge (c k))
      (pairWeight (profile (s i ×ˢ s j) (target (reciprocal (c i)) (reciprocal (c j)))
        (absolute (pairWeight (w i) (w j)))) (w k)) := by
  have hh : occupied E c k = E.image (fun x => (target (reciprocal (c i)) (reciprocal (c j))
      (group i j k x).1, (group i j k x).2)) := by
    unfold occupied
    simp_rw [split_pair hij he]
    rfl
  rw [hh]
  refine contract_left (g := group i j k) _ (group_inj hij he).injOn ?_ ?_ ?_
  · exact fun _ hx => mem_product.mpr ⟨mem_box.mp (hE hx) i,mem_box.mp (hE hx) j⟩
  · intro x _
    rw [split_sum c k,split_pair hij he]
    rfl
  · exact fun x _ => prod_three hij he (fun i => w i (x i))

def PairsAt (ε A : ℝ) :=
  ∀ (q : ℕ) [NeZero q], ∀ (c d : ZMod q) (H K : ℕ), Within H K (addOrderOf c) (addOrderOf d) →
    BoxBound c d H K (A * vol₂ H K ^ ε)

theorem pairs_at (ht : TwoLists) (he : 0 < ε) : ∃ A, 1 ≤ A ∧ PairsAt ε A := by
  obtain ⟨A,hA,h⟩ := ht ε he
  refine ⟨A,hA,?_⟩
  intro q inst c d H K hw
  simpa only [hw.scale_eq,mul_one] using h q c d H K hw.1 hw.2.1

omit [NeZero q] in
theorem pair_within (hij : i ≠ j) (he : others k = {i,j}) (hh : ∀ i, 0 < H i)
    (h : ∀ J, size H J ≤ modulus c J) :
    Within (H i) (H j) (addOrderOf (c i)) (addOrderOf (c j)) := by
  have hs (l : Index) := h {l}
  have hv := h (others k)
  rw [size,modulus,he,prod_insert (by simp [hij]),prod_singleton,lcm_insert,lcm_singleton] at hv
  simp at hv
  refine ⟨hh i,hh j,?_,?_,hv⟩
  · simpa [size,modulus] using hs i
  · simpa [size,modulus] using hs j

theorem pair_volume (hij : i ≠ j) (he : others k = {i,j}) (hh : ∀ i, 0 < H i) :
    vol₂ (H i) (H j) ≤ volume H := by
  have h := size_mono hh (others k)
  rw [size,he,prod_insert (by simp [hij]),prod_singleton] at h
  rw [volume,← size_cast,vol₂,← Nat.cast_mul]
  exact Nat.cast_le.mpr h

end BoxMoments.Triples
