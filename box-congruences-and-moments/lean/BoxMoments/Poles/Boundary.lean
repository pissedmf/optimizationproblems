module

public import BoxMoments.Poles.Functions

/-!
# Escaping coordinates and finite specializations

A block fixed throughout the family cannot escape. Every linear
evaluation retained throughout the family is retained by every
non-escaping block after division by its denominator.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles

variable {ι k : Type*} [Field k] {n : ι → ℕ}
    {S : Set (Vector n k)} {y : Slots n → k}

def affine (y : Slots n → k) : Vector n k := fun i j => (den y i)⁻¹ * num y i j

theorem Limit.nonzero (h : Limit S y) {i} (hi : den y i = 0) : num y i ≠ 0 := by
  intro hv
  obtain ⟨_|j,hj⟩ := h.marked i
  · exact zero_ne_one (hi.symm.trans hj)
  exact zero_ne_one ((congrFun hv j).symm.trans hj)

theorem Limit.fixed (h : Limit S y) (i : ι) (a : Fin (n i) → k)
    (ha : ∀ x ∈ S, x i = a) : den y i ≠ 0 := by
  classical
  intro he
  apply h.nonzero he
  funext j
  have hv := h.homogeneous i (a j) (fun l => if l = j then 1 else 0)
    (fun x hx => by simp [ha x hx])
  simpa [he] using hv

theorem Limit.retain (h : Limit S y) (i : ι) (a : k) (f : Fin (n i) → k)
    (hf : ∀ x ∈ S, ∑ j, x i j * f j = a) (hi : den y i ≠ 0) :
    ∑ j, affine y i j * f j = a := by
  simp only [affine,mul_assoc,← Finset.mul_sum,h.homogeneous i a f hf,inv_mul_cancel_left₀ hi]

variable [Fintype ι]

open Classical in
def escaping (y : Slots n → k) := univ.filter fun i => den y i = 0

theorem mem_escaping {i : ι} : i ∈ escaping y ↔ den y i = 0 := by
  classical
  simp [escaping]

theorem Limit.escapes (h : Limit S y) : (escaping y).Nonempty := by
  obtain ⟨i,hi⟩ := h.infinity
  exact ⟨i,mem_escaping.mpr hi⟩

theorem Limit.outside (h : Limit S y) (J : Finset ι) (a : Vector n k)
    (ha : ∀ x ∈ S, ∀ i ∈ J, x i = a i) : Disjoint J (escaping y) := by
  exact disjoint_left.mpr fun i hi he => h.fixed i (a i) (fun x hx => ha x hx i hi)
    (mem_escaping.mp he)

variable {F : Type*} [Field F] [Algebra k F] [DecidableEq ι]

theorem remove_scale (L : Submodule k F) {t : k} (ht : t ≠ 0) {x : F}
    (h : algebraMap k F t * x ∈ L) : x ∈ L := by
  rw [← Algebra.smul_def] at h
  simpa only [inv_smul_smul₀ ht] using L.smul_mem t⁻¹ h

theorem Limit.boundary (h : Limit S y) (b : BasisData n F) (d : ι → ℕ) (c : Coeff ι F)
    (J : Finset ι) (hd : Disjoint J (escaping y)) (L : Submodule k F)
    (hc : ∀ x ∈ S, Grid.top d c J (value b x) ∈ L) :
    (∏ i ∈ escaping y, value b (num y) i ^ d i) *
      Grid.top d c (J ∪ escaping y) (value b (affine y)) ∈ L := by
  have he := h.contact b d c J L hc
  have hv (i) (hi : i ∉ J ∪ escaping y) : den y i ≠ 0 :=
    fun h0 => hi (mem_union_right _ (mem_escaping.mpr h0))
  have hmul (i) (hi : i ∉ J ∪ escaping y) :
      value b (num y) i = algebraMap k F (den y i) * value b (affine y) i := by
    have hne : algebraMap k F (den y i) ≠ 0 := (map_ne_zero_iff _ (algebraMap k F).injective).mpr (hv i hi)
    unfold affine
    rw [value_smul b (num y) (fun a => (den y a)⁻¹),map_inv₀,mul_inv_cancel_left₀ hne]
  have h0 (i) (hi : i ∈ escaping y) : (algebraMap k F ∘ den y) i = 0 := by
    rw [Function.comp_apply,mem_escaping.mp hi,map_zero]
  rw [form_eq,extract d c J (escaping y) _ _ (value b (affine y)) hd h0 hmul,
    mul_comm (∏ i ∈ escaping y, _),mul_assoc] at he
  apply remove_scale L (t := ∏ i ∈ (J ∪ escaping y)ᶜ, den y i ^ d i)
    (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hv i (mem_compl.mp hi)))
  simpa only [map_prod,map_pow,Function.comp_apply] using he

end BoxMoments.Poles
