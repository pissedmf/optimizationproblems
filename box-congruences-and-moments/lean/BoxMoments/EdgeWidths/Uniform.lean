module

public import BoxMoments.EdgeWidths.Ordinary
public import BoxMoments.EdgeWidths.Deeper

/-!
# The triangle estimate on an integer strict tile
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Conflicts

variable {q G k : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {H : Index → ℕ} {z : Index → ℤ} {K L ε A : ℝ} {N : Powers} {D : Layout}

theorem uniform (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Band N) (hc : Chosen D N H)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hu : Uniform c s) (hB : EnergyBound 3 2 ε L) (hq' : 1 < q)
    (hε : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A)
    (hk : constant A L * volume H ^ ε ≤ K^2) (V : Index → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) V ≤
      8 * ((q.divisors.card:ℝ)^16 * (K^2 * weightMass s V)) := by
  rw [mixed_profile]
  refine (mass_le_cross (box s) (part c univ) (tensor V)).trans ?_
  refine (split _ (fun e _ => em (Costly c e))
    (fun _ he hf => low hm hq hb hc hh hn hv hs h hu he hf V)
    (fun _ he hf => ordinary hB hq' hh.pos hs h he hf hε hA hp hk V)).trans ?_
  have hd : (1:ℝ) ≤ (q.divisors.card:ℝ)^16 := by
    exact one_le_pow₀ (Nat.one_le_cast.mpr (card_pos.mpr ⟨1,Nat.mem_divisors.mpr
      ⟨one_dvd _,NeZero.ne q⟩⟩))
  have ht := le_mul_of_one_le_left (mul_nonneg (sq_nonneg K) (weightMass_nonneg s V)) hd
  linarith only [ht]

theorem strict (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Band N)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hB : EnergyBound 3 2 ε L) (hq' : 1 < q)
    (hε : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A)
    (hk : constant A L * volume H ^ ε ≤ K^2) (V : Index → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) V ≤
      2 * priceFactor q * K^2 * weightMass s V := by
  have ht : size H univ ≤ N.Q := (h univ).trans_eq hm.full
  obtain ⟨B,M,hm',he,hb',hc⟩ := select hm hb ht
  let T := 8 * ((q.divisors.card:ℝ)^16 * K^2)
  refine (mixed_combine s _ V (colours c) (B := T) ?_).trans ?_
  · intro v _
    let U := piece s (colours c) v
    have hsub (i : Index) : U i ⊆ units q (z i) (H i) := (piece_subset _ _ _ i).trans (hs i)
    unfold T
    rw [mul_assoc,mul_assoc]
    exact uniform hm' (hq.trans he.symm) hb' hc hh hn hv hsub h (uniform_piece c s v)
      hB hq' hε hA hp hk V
  have hcard : ((box (labels s (colours c))).card:ℝ) ≤ ((2:ℝ)^q.primeFactors.card)^3 := by
    rw [card_box]
    have hh' := label_count s (colours c)
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin] at hh'
    exact_mod_cast hh'
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ T by unfold T; positivity)) (weightMass_nonneg _ _)).trans_eq ?_
  unfold T priceFactor
  ring

end BoxMoments.EdgeWidths
