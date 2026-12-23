module

public import BoxMoments.Rees.Model

/-!
# The equation in the Laurent algebra

The homogeneous evaluation contributes exactly w = deg P copies
of the third tag. No information about the eventual polynomial P
is required at the stage of adjoining generators.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Rees

open Pairing.Local.Ratio Filtration Divisors

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {m n b c d : ℕ} {F G : R[X]}

theorem homogeneous_map {S : Type*} [CommRing S] (φ : R →+* S)
    (P : ℤ[X]) (x y : R) : φ (hom P x y) = hom P (φ x) (φ y) := by
  simp [hom]

theorem tagged_target (K : Type*) [Field K] [Algebra R K] (m n : ℕ)
    (F G : R[X]) (a b : R) (P : ℤ[X]) :
    target m n (F.map (embed R K)) (G.map (embed R K))
      (tag K third * embed R K a) (tag K third * embed R K b) P =
      tag K (P.natDegree • third) * embed R K (target m n F G a b P) := by
  have ht : tag K third ^ P.natDegree = tag K (P.natDegree • third) := by
    rw [tag,AddMonoidAlgebra.single_pow,one_pow,tag]
  rw [target,hom_scale,ht,coeff_map,coeff_map,target,_root_.map_mul,
    _root_.map_mul,homogeneous_map,mul_left_comm]

theorem equation [CharZero K] [Algebra ℚ K] (hm : F.natDegree ≤ m) (hn : G.natDegree ≤ n)
    (ha : algebraMap R K (F.coeff 0 * G.coeff 0) ≠ 0)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) :
    ∃ (P : ℤ[X]) (Δ : ℕ), P.coeff 0 ≠ 0 ∧ 0 < Δ ∧ Bezout P Δ ∧
      ∃ N : ℕ, 0 < N ∧ ∃ a : ℕ → Laurent K, (∀ i, (book m n b c F G).Good (a i)) ∧
        Equation (tag K (P.natDegree • third) * embed R K
          (target m n F G (topPair m n b c F G).1 (topPair m n b c F G).2 P))
          (tag K (-first) * tag K (-second)) N a := by
  obtain ⟨S,hS,good,hu,hv,hw,hr,hx,hy,hF,hG,hH,⟨f,hf⟩,⟨g,hg⟩⟩ :=
    generators m n b c F G ha
  let u : S := ⟨_,hu⟩
  let v : S := ⟨_,hv⟩
  let w : S := ⟨_,hw⟩
  let x : S := ⟨_,hx⟩
  let y : S := ⟨_,hy⟩
  have hi : Function.Injective S.val.toRingHom := Subtype.val_injective
  have unit := units ha hr hf hg
  have h : Raw m n b c f g x y u v w := by
    refine ⟨?_,?_,unit.1,unit.2,high hF hu hf,high hG hu hg,
      high hH hv (by rw [Polynomial.map_mul,hf,hg,Polynomial.map_mul]),hi ?_,hi ?_⟩
    · rw [← natDegree_map_eq_of_injective hi,hf]
      exact natDegree_map_le.trans hm
    · rw [← natDegree_map_eq_of_injective hi,hg]
      exact natDegree_map_le.trans hn
    · change S.val.toRingHom (f.coeff m ^ b * g.coeff 0 ^ c) =
        tag K (-third) * (tag K third * embed R K (topPair m n b c F G).1)
      rw [← mul_assoc,tag_inverse,one_mul,topPair,_root_.map_mul,_root_.map_pow,
        _root_.map_pow,coeff_eq hf,coeff_eq hg,_root_.map_mul,_root_.map_pow,_root_.map_pow]
    · change S.val.toRingHom (g.coeff n ^ c * f.coeff 0 ^ b) =
        tag K (-third) * (tag K third * embed R K (topPair m n b c F G).2)
      rw [← mul_assoc,tag_inverse,one_mul,topPair,_root_.map_mul,_root_.map_pow,
        _root_.map_pow,coeff_eq hg,coeff_eq hf,_root_.map_mul,_root_.map_pow,_root_.map_pow]
  have ht : u*v ≠ 0 := by
    intro he
    have hh := congrArg S.val.toRingHom he
    rw [_root_.map_mul,map_zero] at hh
    change tag K (-first) * tag K (-second) = 0 at hh
    rw [tag_mul,tag,AddMonoidAlgebra.single_eq_zero] at hh
    exact one_ne_zero hh
  obtain ⟨P,Δ,hP,hΔ,hb',N,hN,a,he⟩ := h.monic hd hb hc ht
  refine ⟨P,Δ,hP,hΔ,hb',N,hN,_,fun i => good _ (a i).property,?_⟩
  have he' := he.map S.val.toRingHom
  rw [target_map,hf,hg,_root_.map_mul] at he'
  rw [← tagged_target]
  exact he'

end BoxMoments.Rees
