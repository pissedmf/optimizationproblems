module

public import BoxMoments.Triples.Large
public import BoxMoments.Analysis.Contraction

/-!
# Recovering the final coordinate over a fixed target

On a pair summing to u and remaining phase z, the record t • z = - t • u
labels two disjoint families. Inside a cell the total value and the record
determine z multiplied by gcd(d,t), where d kills the pair.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q d t D H : ℕ} [NeZero q] {a : ℤ} {c : ZMod q} {s : Finset ℤ}
    {E : Finset (ZMod q × ℤ)}

def merge (c : ZMod q) (e : ZMod q × ℤ) := e.1 + reciprocal c e.2
def left (t : ℕ) (y : ZMod q) := -(t • y)
def right (c : ZMod q) (t : ℕ) (x : ℤ) := t • reciprocal c x

omit [NeZero q] in
theorem gcd_eq {x y : ZMod q} (hd : d • x = d • y) (ht : t • x = t • y) :
    d.gcd t • x = d.gcd t • y := by
  have hk (a : ℕ) (he : a • x = a • y) : addOrderOf (x-y) ∣ a := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,he,sub_self]
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd (hk d hd) (hk t ht))
  rwa [smul_sub,sub_eq_zero] at h

omit [NeZero q] in
theorem matched {e : ZMod q × ℤ} (h : t • merge c e = 0) :
    left t e.1 = right c t e.2 := by
  rw [merge,smul_add,add_eq_zero_iff_eq_neg] at h
  rw [left,right,h,neg_neg]

omit [NeZero q] in
theorem fixed {e e' : ZMod q × ℤ} (hd : d • e.1 = 0) (hd' : d • e'.1 = 0)
    (he : merge c e = merge c e') (ht : right c t e.2 = right c t e'.2) :
    reciprocal (d.gcd t • c) e.2 = reciprocal (d.gcd t • c) e'.2 := by
  rw [scaled_reciprocal,scaled_reciprocal]
  have h := congrArg (fun z : ZMod q => d • z) he
  simp only [merge,smul_add,hd,hd',zero_add] at h
  exact gcd_eq h ht

theorem count_cell (hs : s ⊆ units q a H) (he : ∀ e ∈ E, e.2 ∈ s)
    (hd : ∀ e ∈ E, d • e.1 = 0) (hD : H ≤ D * addOrderOf (d.gcd t • c))
    (i j u : ZMod q) :
    (fibre (fibre E (Prod.map (left t) (right c t)) (i,j)) (merge c) u).card ≤ D := by
  let U := fibre (fibre E (Prod.map (left t) (right c t)) (i,j)) (merge c) u
  have hm (e : ZMod q × ℤ) (h : e ∈ U) : e ∈ E ∧ right c t e.2 = j ∧ merge c e = u := by
    obtain ⟨hh,hh'⟩ := mem_filter.mp h
    obtain ⟨hh,hh''⟩ := mem_filter.mp hh
    exact ⟨hh,congrArg Prod.snd hh'',hh'⟩
  rcases U.eq_empty_or_nonempty with h|⟨e₀,h₀⟩
  · change U.card ≤ D
    simp [h]
  let z := reciprocal (d.gcd t • c) e₀.2
  refine (le_trans ?_ ((one_fibre hs (d.gcd t • c) z).trans
    ((ceilDiv_le_iff_le_mul (addOrderOf_pos _)).mpr (by rwa [mul_comm]))))
  apply card_le_card_of_injOn Prod.snd
  · intro e h
    obtain ⟨hx,hr,hz⟩ := hm e h
    obtain ⟨hy,hs',hz'⟩ := hm _ h₀
    exact mem_filter.mpr ⟨he _ hx,fixed (hd _ hx) (hd _ hy) (hz.trans hz'.symm) (hr.trans hs'.symm)⟩
  · intro e he e' he' heq
    have h := (hm _ he).2.2.trans (hm _ he').2.2.symm
    rw [merge,merge,heq] at h
    exact Prod.ext (add_right_cancel h) heq

theorem merged_profile (hs : s ⊆ units q a H) (he : ∀ e ∈ E, e.2 ∈ s)
    (hd : ∀ e ∈ E, d • e.1 = 0) (ht : ∀ e ∈ E, t • merge c e = 0)
    (hpos : 1 ≤ D) (hD : H ≤ D * addOrderOf (d.gcd t • c)) (w : ZMod q → ℂ) (v : ℤ → ℂ) :
    profNorm E (merge c) (pairWeight w v) ≤ D * (twoNorm univ w * twoNorm s v) := by
  refine matched_count (merge c) w v (fun e h => mem_product.mpr ⟨mem_univ _,he e h⟩)
    (fun e h => matched (ht e h)) (Nat.one_le_cast.mpr hpos) ?_
  exact fun i j u => Nat.cast_le.mpr (count_cell hs he hd hD i j u)

end BoxMoments.Triples
