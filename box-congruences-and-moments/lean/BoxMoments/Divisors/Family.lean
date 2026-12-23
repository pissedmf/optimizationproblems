module

public import BoxMoments.Divisors.Generators

/-!
# The uniform leading-ratio estimate for a family
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Divisors

variable {α : Type*} {p : α → ℕ} {m n b c d : ℕ} {x u v : α → ℚ}
  {F G : (α → ℚ)[X]}

structure Family (p : α → ℕ) (m n b c : ℕ) (F G : (α → ℚ)[X]) (x u v : α → ℚ) : Prop where
  prime : ∀ a, (p a).Prime
  left : F.natDegree ≤ m
  right : G.natDegree ≤ n
  first : ∀ i, Small p (F.coeff i)
  second : ∀ i, Small p (G.coeff i)
  changes : Within p u F
  product : Within p v (F*G)
  relation : F.coeff m ^ b = x * G.coeff n ^ c
  small_x : Small p x
  small_u : Small p u
  small_v : Small p v
  nonzero : ∀ a, x a ≠ 0
  levels : ∀ a, u a * v a ≠ 0

theorem Family.result (h : Family p m n b c F G x u v) (hd : 0 < d)
    (hb : d*b = n) (hc : d*c = m) :
    Result p (fun P a => value m n F G x P a / (u a * v a)) := by
  have hs := ((Supply.single h.small_x).and ((Supply.single h.small_u).and
    ((Supply.single h.small_v).and ((Supply.coeffs h.first).and
    ((Supply.coeffs h.second).and (h.changes.supply.and h.product.supply))))))
  obtain ⟨S,hft,hm,hx,hu,hv,⟨f,hf⟩,⟨g,hg⟩,hu',hv'⟩ := hs.run h.prime
  let r : S := ⟨x,hx⟩
  let s : S := ⟨u,hu⟩
  let t : S := ⟨v,hv⟩
  have hi : Function.Injective S.val.toRingHom := Subtype.val_injective
  have he : Data m n b c f g r s t := by
    refine ⟨?_,?_,hu' f s hf rfl,hv' _ t ?_ rfl,hi ?_⟩
    · rw [← natDegree_map_eq_of_injective hi,hf]
      exact h.left
    · rw [← natDegree_map_eq_of_injective hi,hg]
      exact h.right
    · rw [Polynomial.map_mul,hf,hg]
    · rw [_root_.map_pow,_root_.map_mul,_root_.map_pow,← coeff_map,← coeff_map,hf,hg]
      exact h.relation
  have hr := he.restricted hd hb hc h.prime hm h.nonzero h.levels
  rw [hf,hg] at hr
  exact hr

theorem value_at (m n : ℕ) (F G : (α → ℚ)[X]) (x : α → ℚ) (P : ℤ[X]) (a : α) :
    value m n F G x P a = F.coeff m a * G.coeff n a * (P.map (Int.castRingHom ℚ)).eval (x a) := by
  change point a (value m n F G x P) = _
  rw [value_map,value,coeff_map,coeff_map]
  rfl

theorem within_of_norm (hp : ∀ a, (p a).Prime) (hu : ∀ a, u a ≠ 0) (h0 : F.coeff 0 = 1)
    (hf : ∀ i, 0 < i → ∀ a, padicNorm (p a) (F.coeff i a) ≤ padicNorm (p a) (u a)) :
    Within p u F := by
  refine ⟨h0,fun i hi => ⟨fun a => F.coeff i a / u a,fun a => ?_,?_⟩⟩
  · have : Fact (p a).Prime := ⟨hp a⟩
    rw [padicNorm.div]
    exact div_le_one_of_le₀ (hf i hi a) (padicNorm.nonneg _)
  · funext a
    exact (mul_div_cancel₀ _ (hu a)).symm

end BoxMoments.Divisors
