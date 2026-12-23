module

public import BoxMoments.CubeRatios.Direction
public import BoxMoments.Analysis.Contraction

/-!
# Grouping three lists by a finite set of ratios

On one ratio the first two input residues determine each other.
The third input stays free. The small exceptional set is bounded
by ordinary Cauchy–Schwarz.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Periods Finset

variable {p : ℕ} {γ : Type*} [DecidableEq γ] [Fintype γ]
  {E : Points} {s t u : Finset ℤ} {B : ℝ} {z : Triple → γ}
  {A : Finset (ZMod (p^2))}

def label (p : ℕ) (e : Triple) := tag p (one e) (Periods.two e)

structure Control (E : Points) (z : Triple → γ) (A : Finset (ZMod (p^2))) (B : ℝ) : Prop where
  units : ∀ e ∈ E, IsUnit (one e:ZMod (p^2)) ∧ IsUnit (Periods.two e:ZMod (p^2))
  rare : ∀ U ⊆ E, ∀ v, (∀ e ∈ U, z e = v) → (∀ e ∈ U, label p e ∉ A) → (U.card:ℝ) ≤ B
  refined : ∀ U ⊆ E, ∀ v, (∀ e ∈ U, z e = v) → ∀ i : ZMod (p^2),
    (∀ e ∈ U, (one e:ZMod (p^2)) = i) → (U.card:ℝ) ≤ B

variable (w v a : ℤ → ℂ)

theorem Control.matched (h : Control E z A B) (he : E ⊆ s ×ˢ (t ×ˢ u))
    (hb : 1 ≤ B) (j : ZMod (p^2)) :
    profNorm (fibre E (label p) j) z (pairWeight w (pairWeight v a)) ≤
      B * (twoNorm s w * (twoNorm t v * twoNorm u a)) := by
  rw [← pair_norm t u]
  let f := fun x : ℤ => j*(x:ZMod (p^2))
  let g := fun y : ℤ × ℤ => (y.1:ZMod (p^2))
  let S := fibre E (label p) j
  have hm (e : Triple) (hx : e ∈ S) : f e.1 = g e.2 := by
    obtain ⟨hh,hj⟩ := mem_filter.mp hx
    unfold f
    rw [← hj]
    exact tag_mul (h.units e hh).1 (Periods.two e)
  refine matched_count z w (pairWeight v a) ((filter_subset _ _).trans he) hm hb ?_
  intro i l y
  let U := fibre (fibre S (Prod.map f g) (i,l)) z y
  have hsub : U ⊆ E := fun _ hx =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  apply h.refined U hsub y (fun _ hx => (mem_filter.mp hx).2) (j⁻¹ * i)
  intro e hx
  have hu := h.units _ (hsub hx)
  have hs := (mem_filter.mp (mem_filter.mp hx).1)
  have hj : label p e = j := (mem_filter.mp hs.1).2
  have hn : IsUnit j := hj ▸ tag_unit hu.1 hu.2
  have hf : j*(one e:ZMod (p^2)) = i := (Prod.mk.inj hs.2).1
  rw [← hf,← mul_assoc,ZMod.inv_mul_of_unit _ hn,one_mul]

theorem Control.profile (h : Control E z A B) (he : E ⊆ s ×ˢ (t ×ˢ u))
    (hb : 1 ≤ B) :
    profNorm E z (pairWeight w (pairWeight v a)) ≤
      (1+A.card)*B * (twoNorm s w * (twoNorm t v * twoNorm u a)) := by
  let R := E.filter (fun e => label p e ∉ A)
  have hc : E ⊆ R ∪ A.biUnion (fibre E (label p)) := by
    intro e hx
    by_cases hj : label p e ∈ A
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hj,mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,hj⟩)
  have hr (i : γ) : ((fibre R z i).card:ℝ) ≤ B :=
    h.rare _ ((filter_subset _ R).trans (filter_subset _ E)) i (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  apply (profNorm_remainder z _ hc).trans
  apply (add_le_add (profNorm_count z _ hb hr ((filter_subset _ _).trans he))
    (sum_le_sum (s := A) (fun j _ => h.matched w v a he hb j))).trans
  rw [sum_const,nsmul_eq_mul,pair_norm,pair_norm]
  exact le_of_eq (by ring)

end BoxMoments.CubeRatios
