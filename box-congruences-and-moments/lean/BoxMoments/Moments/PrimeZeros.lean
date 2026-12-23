module

public import BoxMoments.Moments.PrimePieces
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Zeros of proper rational functions

A zero of the numerator gets its own singleton piece. On that piece the
numerator may be replaced by one, since changing the value of the phase
at the only point just rotates the character sum.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments

theorem interval_cast_injective {q H : ℕ} {a : ℤ} (hh : H ≤ q) :
    Set.InjOn (fun x : ℤ => (x : ZMod q)) (interval a H : Set ℤ) := by
  intro x hx y hy e
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y q).mp e
  have hx' := mem_interval.mp hx
  have hy' := mem_interval.mp hy
  have hz : (y - x).natAbs < (q : ℤ).natAbs := by omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hz)).symm

namespace RationalData

variable {p : ℕ} [Fact p.Prime]

def zeroLabel (P : (ZMod p)[X]) (x : ℤ) : Option ℤ :=
  if P.eval (x : ZMod p) = 0 then some x else none

theorem zeroLabel_card {a : ℤ} {H : ℕ} {s : Finset ℤ} {P : (ZMod p)[X]}
    (hs : s ⊆ interval a H) (hh : H ≤ p) (hp : P ≠ 0) :
    (s.image (zeroLabel P)).card ≤ P.natDegree + 1 := by
  let t := s.filter (fun x : ℤ => P.eval (x : ZMod p) = 0)
  have ht : t.card ≤ P.roots.toFinset.card := by
    refine card_le_card_of_injOn (fun x : ℤ => (x : ZMod p)) ?_ ?_
    · exact fun x hx => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hx).2)
    · exact (interval_cast_injective hh).mono fun _ hx => hs (mem_filter.mp hx).1
  have hsub : s.image (zeroLabel P) ⊆ insert none (t.image some) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [zeroLabel]
    split
    · next h => exact mem_insert_of_mem (mem_image_of_mem some (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_insert_self _ _
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (ht.trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))))

variable {ι : Type*} {r d H : ι → ℕ} {a : ι → ℤ} {s : ι → Finset ℤ}

def splitZeros (D : RationalData p r) (i : ι) := zeroLabel (D.P i)

def replaceZeros (D : RationalData p r) (v : ι → Option ℤ) : RationalData p r where
  P i := if v i = none then D.P i else 1
  Q := D.Q
  small i := by
    have hi := D.small i
    split
    · exact hi
    · rw [natDegree_one]
      omega
  bound := D.bound
  monic := D.monic

theorem zero_piece {D : RationalData p r} {v : ι → Option ℤ}
    {i : ι} {x : ℤ} (hx : x ∈ piece s D.splitZeros v i) :
    (if (D.P i).eval (x : ZMod p) = 0 then some x else none) = v i :=
  (mem_piece.mp hx).2

theorem replacement_unit (D : RationalData p r) (v : ι → Option ℤ) (i : ι)
    (x : ℤ) (hx : x ∈ piece s D.splitZeros v i) :
    IsUnit (((D.replaceZeros v).P i).eval (x : ZMod p)) := by
  have h := zero_piece hx
  simp only [replaceZeros]
  split
  · next hv =>
    apply isUnit_iff_ne_zero.mpr
    intro he
    simp [he, hv] at h
  · simp

theorem replacement_shift (D : RationalData p r) (v : ι → Option ℤ) (i : ι) :
    ∃ c, ∀ x ∈ piece s D.splitZeros v i, D.phase (fun _ => 1) i x =
      (D.replaceZeros v).phase (fun _ => 1) i x + c := by
  cases hv : v i with
  | none => exact ⟨0, fun x _ => by simp [phase,replaceZeros,hv]⟩
  | some y =>
    refine ⟨D.phase (fun _ => 1) i y - (D.replaceZeros v).phase (fun _ => 1) i y, ?_⟩
    intro x hx
    have h := zero_piece hx
    rw [hv] at h
    split at h
    · obtain rfl := Option.some.inj h
      abel
    · contradiction

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : ℕ} {L : ι → ℝ} {ε A : ℝ}

def rationalCost (d : ι → ℕ) (A : ℝ) := (∏ i, (d i : ℝ)) * primeCost ι A

theorem proper_moment (D : RationalData p r) (hdr : ∀ i, r i ≤ d i)
    (h : Path.Tiled (Grid.rect d) K ε A) (he : 0 ≤ ε)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hf : budget d L univ ≤ p)
    (hs : ∀ i, s i ⊆ interval (a i) (H i)) (hH : ∀ i, H i ≤ p)
    (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod p)))
    (hn : ∀ i, D.P i ≠ 0) (w : ι → ℤ → ℂ) :
    mixed s (D.phase (fun _ => 1)) w ≤
      rationalCost d A * (volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  have hc : ((box (labels s D.splitZeros)).card : ℝ) ≤ ∏ i, (d i : ℝ) := by
    rw [card_box]
    exact_mod_cast prod_le_prod (s := univ) fun i _ =>
      (zeroLabel_card (hs i) (hH i) (hn i)).trans ((D.small i).trans_le (hdr i))
  have hm := mixed_combine s (D.phase (fun _ => 1)) w D.splitZeros
    (B := primeCost ι A * (volume H ^ ε * ∏ i, sides H i / L i)) fun v _ => by
      rw [mixed_shift (D.replacement_shift (s := s) v) w]
      exact (D.replaceZeros v).nonzero_moment hdr h he hl hh hf
        (fun i => (piece_subset _ _ _ i).trans (hs i)) hH
        (fun i x hx => hu i x (mem_piece.mp hx).1) (D.replacement_unit v) w
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (weightMass_nonneg s w))
  rw [rationalCost, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans
      (Orientation.loss_ge_one.trans (le_max_left _ _))))
    (zero_le_one.trans (pay_ge_one he hl hh))

end RationalData

end BoxMoments
