module

public import BoxMoments.Analysis.Contraction

/-!
# A weighted convolution with one factor in a subgroup

For a homomorphism to any finite group, the mass of the convolution
is bounded by the mass of the first profile times the mass of the
absolute second profile pushed to the quotient.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {G H β : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]
  {s : Finset G} {t : Finset β} {f : G →+ H}

def translateSum (z : β → G) (e : G × β) := e.1 + z e.2

omit [DecidableEq G] in
theorem translate_mass (w : G → ℂ) (a : G) (v : ℂ) :
    twoNorm univ (fun x => w (x-a) * v) = twoNorm univ w * ‖v‖ := by
  have he : ∑ x, ‖w (x-a)‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 :=
    (Equiv.subRight a).sum_comp fun y => ‖w y‖^2
  simp only [twoNorm,mass,norm_mul,mul_pow,← sum_mul,he,
    Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),Real.sqrt_sq (norm_nonneg v)]

omit [DecidableEq G] [Fintype G] [Fintype H] [DecidableEq H] in
theorem y_map (z : β → G) (hf : ∀ x ∈ s, f x = 0) (a : G × β) (ha : a ∈ s ×ˢ t) :
    f (translateSum z a) = f (z a.2) := by
  rw [translateSum,map_add,hf _ (mem_product.mp ha).1,zero_add]

omit [Fintype G] [Fintype H] in
theorem convolution_term (z : β → G) (hf : ∀ x ∈ s, f x = 0)
    (w : G → ℂ) (v : β → ℂ) (y : G) (h : H) (hy : f y = h) :
    ‖profile (s ×ˢ t) (translateSum z) (absolute (pairWeight w v)) y‖ ≤
      ‖∑ b ∈ fibre t (fun b => f (z b)) h, absolute w (y-z b) * absolute v b‖ := by
  classical
  let E := fibre (s ×ˢ t) (translateSum z) y
  have ht (e : G × β) (he : e ∈ E) : e.1 = y - z e.2 :=
    eq_sub_iff_add_eq.mpr (mem_filter.mp he).2
  have hinj : Set.InjOn Prod.snd E := fun a ha b hb h =>
    Prod.ext ((ht _ ha).trans ((congrArg (fun x => y-z x) h).trans (ht _ hb).symm)) h
  have hsub : E.image Prod.snd ⊆ fibre t (fun b => f (z b)) h := by
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    obtain ⟨he,heq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_product.mp he).2, (y_map z hf _ he).symm.trans
      ((congrArg f heq).trans hy)⟩
  rw [norm_profile_absolute]
  simp only [absolute,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun e he => by rw [pairWeight,norm_mul,ht e he])

omit [Fintype H] in
theorem convolution_cell (z : β → G) (hf : ∀ x ∈ s, f x = 0)
    (w : G → ℂ) (v : β → ℂ) (h : H) :
    twoNorm (fibre univ f h) (profile (s ×ˢ t) (translateSum z) (absolute (pairWeight w v))) ≤
      twoNorm univ w * ‖profile t (fun b => f (z b)) (absolute v) h‖ := by
  let g (b : β) (y : G) := absolute w (y-z b) * absolute v b
  let T := fibre t (fun b => f (z b)) h
  refine le_trans (b := twoNorm (fibre univ f h) (fun y => ∑ b ∈ T, g b y)) ?_ ?_
  · exact Real.sqrt_le_sqrt (sum_le_sum fun y hy =>
      pow_le_pow_left₀ (norm_nonneg _) (convolution_term z hf w v y h (mem_filter.mp hy).2) 2)
  · refine (twoNorm_sum _ T g).trans ?_
    rw [norm_profile_absolute,mul_sum]
    apply sum_le_sum
    intro b _
    refine (Real.sqrt_le_sqrt (mass_mono (filter_subset _ _) (g b))).trans_eq ?_
    rw [show √(mass univ (g b)) = twoNorm univ (g b) from rfl]
    unfold g
    rw [translate_mass,twoNorm,mass_absolute]
    simp [absolute,twoNorm]

theorem convolution_bound (z : β → G) (hf : ∀ x ∈ s, f x = 0)
    (w : G → ℂ) (v : β → ℂ) :
    mass univ (profile (s ×ˢ t) (translateSum z) (absolute (pairWeight w v))) ≤
      mass univ w * mass univ (profile t (fun b => f (z b)) (absolute v)) := by
  rw [mass,← sum_fiberwise univ f]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  have hx := pow_le_pow_left₀ (twoNorm_nonneg _ _) (convolution_cell (t := t) z hf w v h) 2
  rw [twoNorm_sq,mul_pow,twoNorm_sq] at hx
  exact hx

end BoxMoments
