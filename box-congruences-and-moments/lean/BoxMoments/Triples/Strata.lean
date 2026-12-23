module

public import BoxMoments.Triples.Choice

/-!
# Restricting a signed profile to the available full budgets
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.RationalData

namespace BoxMoments

theorem sum_profile_mass {α β ι : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]
    {E : Finset α} (z : α → β) (w : α → ℂ) (f : α → ι) (S : Finset ι)
    (h : ∀ x ∈ E, f x ∈ S) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ i ∈ S, (fibre E f i).Nonempty → mass univ (profile (fibre E f i) z w) ≤ B) :
    mass univ (profile E z w) ≤ (S.card:ℝ)^2 * B := by
  have hu : twoNorm univ (profile E z w) ≤ (S.card:ℝ) * √B := by
    refine (twoNorm_split univ E z f S h w).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => Real.sqrt_le_sqrt ?_
    rcases (fibre E f i).eq_empty_or_nonempty with he|hn
    · rw [he]
      simpa [mass,profile,fibre] using hb
    · exact hc i hi hn
  have hh := pow_le_pow_left₀ (twoNorm_nonneg _ _) hu 2
  rwa [twoNorm_sq,mul_pow,Real.sq_sqrt hb] at hh

namespace Triples

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {H : Index → ℕ} {s : Index → Finset ℤ}
  {u : Index → ℤ} {A K ε : ℝ}

def shapes (q : ℕ) : Finset Shape := box fun _ => q.divisors

theorem shapes_card (q : ℕ) : (shapes q).card = q.divisors.card ^ 8 := by
  rw [shapes,card_box,prod_const,card_univ]
  rfl

theorem order_mem (c : Index → ZMod q) (x : Point) : orders c x ∈ shapes q :=
  mem_box.mpr fun _ => Nat.mem_divisors.mpr ⟨conductor_dvd _,NeZero.ne _⟩

def good (c : Index → ZMod q) (H : Index → ℕ) (s : Index → Finset ℤ) :=
  (box s).filter fun x => size H univ ≤ 2 * amount c univ (orders c x univ)

def constant (A K : ℝ) := max K ((2:ℝ)^2 * A)

theorem constant_one (hA : 1 ≤ A) (K : ℝ) : 1 ≤ constant A K :=
  le_max_of_le_right (one_le_mul_of_one_le_of_one_le (by norm_num) hA)

theorem good_mass (hb : EnergyBound 3 2 ε K) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (h : ∀ J, size H J ≤ modulus c J)
    (he : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A) (w : Index → ℤ → ℂ) :
    profileMass (good c H s) c w ≤ (q.divisors.card:ℝ)^16 *
      (constant A K * volume H ^ ε * weightMass s w) := by
  have hC := zero_le_one.trans (constant_one hA K)
  have hv := Real.rpow_nonneg (volume_nonneg H) ε
  have hb' : EnergyBound 3 (↑(2:ℕ)) ε K := by simpa
  have hd : (q.divisors.card:ℝ)^16 = ((shapes q).card:ℝ)^2 := by
    rw [shapes_card,Nat.cast_pow,← pow_mul]
  rw [hd]
  refine sum_profile_mass _ _ (orders c) _ (fun x _ => order_mem c x)
    (mul_nonneg (mul_nonneg hC hv) (weightMass_nonneg _ _)) ?_
  rintro f _ ⟨x,hx⟩
  have hfull := (mem_filter.mp (mem_filter.mp hx).1).2
  rw [(mem_filter.mp hx).2] at hfull
  have ht := small_piece (E := fibre (good c H s) (orders c) f) hb' (by decide) hq hh hs
    ((filter_subset _ _).trans (filter_subset _ _)) h (fun _ h => (mem_filter.mp h).2)
    hfull he hA hp w
  simpa only [Nat.cast_ofNat,constant,profileMass] using ht

end Triples

end BoxMoments
