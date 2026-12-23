module

public import BoxMoments.Arithmetic.Bands
public import BoxMoments.Analysis.Partition

/-!
# Simultaneous orientation at a prime power

This proves Lemma 7.1. The label stores the pattern for every possible
lower endpoint of the high band. It uses a slightly larger finite alphabet
than necessary, but its size depends only on the number of lists.
-/

@[expose] public section

namespace BoxMoments.Orientation

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {p q a g : ℕ} [NeZero q]

def mesh (ι : Type*) [Fintype ι] := 2 * Fintype.card ι

def limit (ι : Type*) [Fintype ι] := mesh ι ^ Fintype.card ι

abbrev Record (ι : Type*) [Fintype ι] := ι → Fin (limit ι + 1) → Option Bool

/-- The fixed partition pulled back to each input list. -/
def record (p g : ℕ) (b : ι → ℕ) (v : ZMod q) : Record ι :=
  fun j k => mark (mesh ι) (k.val • p^(b j - (g+1)) • v)

omit [DecidableEq ι] in
theorem mesh_pos [Nonempty ι] : 0 < mesh ι := Nat.mul_pos (by decide) Fintype.card_pos

omit [DecidableEq ι] in
theorem limit_pos [Nonempty ι] : 0 < limit ι := Nat.pow_pos mesh_pos

omit [DecidableEq ι] in
theorem card_mesh (S : Finset ι) : S.card ≤ mesh ι :=
  S.card_le_univ.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

/-- Starting with arbitrary nonempty sublists on which the records are
constant, choose signs simultaneously for every subset of S. -/
theorem orient_band [Nonempty ι] (hp : p.Prime) (hq : q = p^a)
    (hg : limit ι < p^(g+1)) (b : ι → ℕ) (s : ι → Finset α) (z : ι → α → ZMod q)
    (x₀ : ι → α) (hx₀ : x₀ ∈ box s)
    (hz : ∀ i, ∀ x ∈ s i, addOrderOf (z i x) = p^(b i))
    (hr : ∀ i, ∀ x ∈ s i, record p g b (z i x) = record p g b (z i (x₀ i)))
    (S : Finset ι) :
    ∃ σ : ι → Bool, ∀ J ⊆ S, ∀ x ∈ box s, ∀ i ∈ J,
      p^(b i) ≤ p^(g * Fintype.card ι) * addOrderOf (∑ j ∈ J, orient σ z j (x j)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ => false, ?_⟩
      intro J hj x hx i hi
      exact (notMem_empty i (hj hi)).elim
    obtain ⟨j, hj, hsep, hw⟩ := highest_band b g S hs
    have hwidth (i : ι) (hi : i ∈ S) : b i + g ≤ b j + g * Fintype.card ι :=
      (hw i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ S.card_le_univ) _)
    by_cases hsmall : b j ≤ g
    · refine ⟨fun _ => false, ?_⟩
      intro J hjS x _ i hi
      have hw' := hwidth i (hjS hi)
      refine le_trans (Nat.pow_le_pow_right hp.pos (show b i ≤ g * Fintype.card ι by omega)) ?_
      exact Nat.le_mul_of_pos_right _ (addOrderOf_pos _)
    let U := S.filter (fun i => b i < b j)
    have hu : U ⊂ S := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (lt_irrefl _) (mem_filter.mp (h hj)).2
    obtain ⟨σ₀, hσ₀⟩ := ih U hu
    let r := b j - (g+1)
    have he : r + (g+1) = b j := Nat.sub_add_cancel (by omega)
    let y (i : ι) := p^r • z i (x₀ i)
    obtain ⟨k, _, hk⟩ := simultaneous (mesh_pos (ι := ι)) y
    let σ (i : ι) := if b j ≤ b i then (record p g b (z i (x₀ i)) j k).getD false else σ₀ i
    refine ⟨σ, ?_⟩
    intro J hjS x hx i hi
    by_cases hhigh : ∃ v ∈ J, b j ≤ b v
    · have hn : p^r • (∑ v ∈ J, orient σ z v (x v)) ≠ 0 := by
        refine nonzero_band (r := r) J b (b j) (mesh ι) k.val (card_mesh J)
          (fun v => z v (x v)) σ hhigh ?_ ?_
        · intro v hv hlow
          have hgap := hsep v (hjS hv) hlow
          exact scaled_zero _ (hz v _ (mem_box.mp hx v)) (by omega) _
        · intro v _ htop
          have hlarge : limit ι < addOrderOf (y v) :=
            order_of_scaled _ hp.pos (hz v _ (mem_box.mp hx₀ v)) hg (he.trans_le htop)
          obtain ⟨sg, hsg⟩ := hk v hlarge
          have hm : record p g b (z v (x₀ v)) j k = some sg := hsg
          have hσ : σ v = sg := by simp only [σ, ite_eq_left htop, hm, Option.getD_some]
          rw [hσ]
          apply small_of_mark
          change record p g b (z v (x v)) j k = some sg
          rw [hr v _ (mem_box.mp hx v), hm]
      have hw' := hwidth i (hjS hi)
      calc
        _ ≤ p^(g * Fintype.card ι + (r+1)) := Nat.pow_le_pow_right hp.pos (by omega)
        _ = _ * p^(r+1) := pow_add _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (order_lower hp hq _ hn)
    · have hl (v : ι) (hv : v ∈ J) : b v < b j :=
        lt_of_not_ge (fun h => hhigh ⟨v, hv, h⟩)
      have hju : J ⊆ U := fun v hv => mem_filter.mpr ⟨hjS hv, hl v hv⟩
      have heq : (∑ v ∈ J, orient σ z v (x v)) = ∑ v ∈ J, orient σ₀ z v (x v) := by
        exact sum_congr rfl fun v hv => by simp [orient, σ, not_le.mpr (hl v hv)]
      rw [heq]
      exact hσ₀ J hju x hx i hi

/-- Lemma 7.1 with a uniform label type. The loss is exactly one at
primes above the simultaneous approximation cutoff. -/
theorem prime_power [Nonempty ι] (hp : p.Prime) (hq : q = p^a)
    (s : ι → Finset α) (z : ι → α → ZMod q) (m : ι → ℕ)
    (hm : ∀ i, m i ∣ q) (hz : ∀ i, ∀ x ∈ s i, addOrderOf (z i x) = m i) :
    ∃ l : ι → α → Record ι, ∀ v ∈ box (labels s l), ∃ σ : ι → Bool,
      ∀ x ∈ box (piece s l v), ∀ J : Finset ι, ∀ i ∈ J,
      m i ≤ (if limit ι < p then 1 else limit ι ^ Fintype.card ι) *
        addOrderOf (∑ j ∈ J, orient σ z j (x j)) := by
  have hex (i : ι) : ∃ t, m i = p^t := by
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (show m i ∣ p^a from hq ▸ hm i)
    exact ⟨t, ht⟩
  choose b hb using hex
  let g := Nat.log p (limit ι)
  have hg : limit ι < p^(g+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hgl : p^g ≤ limit ι := Nat.pow_log_le_self p limit_pos.ne'
  have hloss : p^(g * Fintype.card ι) ≤ if limit ι < p then 1 else limit ι ^ Fintype.card ι := by
    rw [pow_mul]
    split_ifs with h
    · have he : g = 0 := by
        by_contra hn
        have ht : p ^ 1 ≤ p ^ g := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hn)
        rw [pow_one] at ht
        exact (not_le_of_gt h) (ht.trans hgl)
      simp [he]
    · exact Nat.pow_le_pow_left hgl _
  let l (i : ι) (x : α) := record p g b (z i x)
  refine ⟨l, fun v hv => ?_⟩
  choose x₀ hx₀ using (piece_nonempty hv)
  have hrec (i : ι) (x : α) (hx : x ∈ piece s l v i) :
      record p g b (z i x) = record p g b (z i (x₀ i)) :=
    (mem_piece.mp hx).2.trans (mem_piece.mp (hx₀ i)).2.symm
  obtain ⟨σ, hσ⟩ := orient_band hp hq hg b (piece s l v) z x₀ (mem_box.mpr hx₀)
    (fun i x hx => (hz i x (mem_piece.mp hx).1).trans (hb i)) hrec univ
  refine ⟨σ, fun x hx J i hi => ?_⟩
  rw [hb i]
  exact (hσ J (subset_univ _) x hx i hi).trans (Nat.mul_le_mul_right _ hloss)

end BoxMoments.Orientation
