module

public import BoxMoments.Triples.Recovery

/-!
# Two uniform profile estimates

At a large joint conductor the threshold M² suffices. If the half-order
test for a pair of width product U fails, its conductor times the remaining
width is less than U M and hence less than M².
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q D : ℕ} [NeZero q] {s : Index → Finset ℤ} {H : Index → ℕ}
  {u : Index → ℤ} {c : Index → ZMod q} {E : Finset Point} {k : Index} {A K ε : ℝ}

theorem modulus_dvd (c : Index → ZMod q) (J : Finset Index) : modulus c J ∣ q :=
  Finset.lcm_dvd fun _ _ => conductor_dvd _

theorem modulus_pos (c : Index → ZMod q) (J : Finset Index) : 0 < modulus c J :=
  lcm_pos (fun i => addOrderOf_pos (c i)) J

omit [NeZero q] in
theorem kills (c : Index → ZMod q) (J : Finset Index) (x : Point) :
    modulus c J • part c J x = 0 := by
  rw [part,smul_sum]
  apply sum_eq_zero
  intro i hi
  rw [reciprocal,← smul_mul_assoc,addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (show addOrderOf (c i) ∣ modulus c J from dvd_lcm hi),zero_mul]

theorem split_modulus (c : Index → ZMod q) (k : Index) :
    modulus c univ ≤ modulus c (others k) * third c k (modulus c (others k)) q := by
  let m := modulus c (others k)
  have hg : Nat.gcd m q = m := Nat.gcd_eq_left (modulus_dvd _ _)
  unfold third
  rw [hg]
  apply Nat.le_of_dvd (Nat.mul_pos (modulus_pos _ _) (addOrderOf_pos _))
  refine Finset.lcm_dvd fun i hi => ?_
  by_cases h : i = k
  · subst i
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,mul_comm,mul_smul]
    exact addOrderOf_nsmul_eq_zero _
  · exact dvd_mul_of_dvd_left (dvd_lcm (other_mem.mpr h)) _

theorem large_third (hh : ∀ i, 0 < H i) (hbig : size H univ ^ 2 ≤ modulus c univ)
    (hsmall : modulus c (others k) < size H (others k) ^ 2) :
    H k ≤ third c k (modulus c (others k)) q := by
  apply Nat.le_of_mul_le_mul_left _ (modulus_pos c (others k))
  calc
    _ ≤ size H (others k)^2 * H k := Nat.mul_le_mul_right _ hsmall.le
    _ = size H (others k) * size H univ := by rw [sq,mul_assoc,size_split]
    _ ≤ size H univ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (size_mono hh _)
    _ ≤ _ := hbig.trans (split_modulus c k)

theorem relax_bound {B C T : ℝ} (h : profileMass E c w ≤ B * T * weightMass s w)
    (ht : 0 ≤ T) (hb : B ≤ C) : profileMass E c w ≤ C * T * weightMass s w :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ht) (weightMass_nonneg _ _))

theorem large_joint (hb : EnergyBound 3 D ε K) (hD : 1 ≤ D) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (h : ∀ J, size H J ≤ modulus c J) (hbig : size H univ ^ 2 ≤ modulus c univ)
    (he : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A) (w : Index → ℤ → ℂ) :
    profileMass (box s) c w ≤ max K ((D:ℝ)^2 * A) * volume H ^ ε * weightMass s w := by
  have hv := Real.rpow_nonneg (volume_nonneg H) ε
  by_cases hsmall : ∃ k, modulus c (others k) < size H (others k) ^ 2
  · obtain ⟨k,hsmall⟩ := hsmall
    have hsep := large_third hh hbig hsmall
    have hq' (x : Point) (_ : x ∈ box s) : q • part c univ x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (conductor_dvd _)
    refine relax_bound (remaining hh hs (Subset.refl _) h (fun x _ => kills c (others k) x)
      hq' hD (hsep.trans (Nat.le_mul_of_pos_left _ hD)) he hA hp w) hv (le_max_right _ _)
  · push Not at hsmall
    refine relax_bound (large_bound hb (Nat.one_le_cast.mpr hD) hq hh hs h ?_ w) hv
      (le_max_left _ _)
    intro J hJ
    rcases subset_cases J with rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩ | rfl
    · simp at hJ
    · simp at hJ
    · exact hsmall k
    · exact hbig

theorem small_piece {f : Shape} (hb : EnergyBound 3 D ε K) (hD : 1 ≤ D) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hE : E ⊆ box s) (h : ∀ J, size H J ≤ modulus c J)
    (hf : ∀ x ∈ E, orders c x = f) (hfull : size H univ ≤ D * amount c univ (f univ))
    (he : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A) (w : Index → ℤ → ℂ) :
    profileMass E c w ≤ max K ((D:ℝ)^2 * A) * volume H ^ ε * weightMass s w := by
  have hv := Real.rpow_nonneg (volume_nonneg H) ε
  by_cases hsmall : ∃ k, amount c (others k) (f (others k)) < size H (others k)
  · obtain ⟨k,hsmall⟩ := hsmall
    exact relax_bound (failure hh hs hE h hD hf hfull hsmall he hA hp w) hv (le_max_right _ _)
  push Not at hsmall
  rcases E.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · have h0 : profileMass ∅ c w = 0 := by simp [profileMass,mass,profile,fibre]
    rw [h0]
    exact mul_nonneg (mul_nonneg (le_max_of_le_right (mul_nonneg (sq_nonneg _)
      (zero_le_one.trans hA))) hv) (weightMass_nonneg _ _)
  refine relax_bound (fixed_bound hb hD hq hh hs hE hf ?_ w) hv (le_max_left _ _)
  intro J
  rcases subset_cases J with rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩ | rfl
  · simpa [size,empty_amount] using hD
  · rw [← hf x hx,single_order (on_units hs x (hE hx)),single_amount]
    exact (h {i}).trans (by simpa [modulus] using Nat.le_mul_of_pos_left (addOrderOf (c i)) hD)
  · exact (hsmall k).trans (Nat.le_mul_of_pos_left _ hD)
  · exact hfull

end BoxMoments.Triples
