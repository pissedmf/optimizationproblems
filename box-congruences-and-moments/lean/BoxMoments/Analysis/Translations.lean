module

public import BoxMoments.Analysis.Mixed

/-!
# Invariance under translations of phases and removal of zero weights
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α : Type*} {q : ℕ} [NeZero q]

theorem wave_shift {s : Finset α} {z f : α → ZMod q} {c : ZMod q}
    (h : ∀ x ∈ s, f x = z x + c) (w : α → ℂ) (u : ZMod q) :
    wave s f w u = wave s z w u * ZMod.stdAddChar (c*u) := by
  rw [wave, wave, sum_mul]
  exact sum_congr rfl fun x hx => by rw [h x hx, add_mul, AddChar.map_add_eq_mul, mul_assoc]

theorem wave_norm_shift {s : Finset α} {z f : α → ZMod q} {c : ZMod q}
    (h : ∀ x ∈ s, f x = z x + c) (w : α → ℂ) (u : ZMod q) :
    ‖wave s f w u‖ = ‖wave s z w u‖ := by
  rw [wave_shift h, norm_mul, AddChar.norm_apply, mul_one]

variable [Fintype ι] {s t : ι → Finset α} {z f : ι → α → ZMod q} {w : ι → α → ℂ}

theorem mixed_shift (h : ∀ i, ∃ c, ∀ x ∈ s i, f i x = z i x + c) (w : ι → α → ℂ) :
    mixed s f w = mixed s z w := by
  rw [mixed_eq, mixed_eq]
  congr 1
  refine sum_congr rfl fun u _ => prod_congr rfl fun i _ => ?_
  obtain ⟨c, hc⟩ := h i
  rw [wave_norm_shift (c := c) hc]

theorem mixed_zero_outside (ht : ∀ i, t i ⊆ s i)
    (h0 : ∀ i, ∀ x ∈ s i, x ∉ t i → w i x = 0) (z : ι → α → ZMod q) :
    mixed s z w = mixed t z w := by
  have hh (i : ι) (u : ZMod q) : wave (s i) (z i) (w i) u = wave (t i) (z i) (w i) u :=
    (sum_subset (ht i) fun x hx hn => by rw [h0 i x hx hn, zero_mul]).symm
  simp only [mixed_eq, hh]

theorem weightMass_zero_outside (ht : ∀ i, t i ⊆ s i)
    (h0 : ∀ i, ∀ x ∈ s i, x ∉ t i → w i x = 0) :
    weightMass s w = weightMass t w := by
  refine prod_congr rfl fun i _ => ?_
  exact (sum_subset (ht i) fun x hx hn => by simp [h0 i x hx hn]).symm

end BoxMoments
