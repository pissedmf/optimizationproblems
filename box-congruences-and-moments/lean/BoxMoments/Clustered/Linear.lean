module

public import BoxMoments.Clustered.Site

/-!
# Evaluating a row of Taylor polynomials over an extension
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Clustered

open Scaling

variable {J k R S : Type*} [Fintype J] [Field k] [CommRing R] [CommRing S]

def linear (b : J → k[X]) (f : k →+* R) (x : J → R) : R[X] :=
  ∑ j, C (x j) * (b j).map f

theorem linear_coeff (b : J → k[X]) (f : k →+* R) (x : J → R) (n : ℕ) :
    (linear b f x).coeff n = ∑ j, x j * f ((b j).coeff n) := by
  simp only [linear,finsetSum_coeff,coeff_C_mul,coeff_map]

theorem linear_eval (b : J → k[X]) (f : k →+* R) (x : J → R) (y : R) :
    (linear b f x).eval y = ∑ j, x j * (b j).eval₂ f y := by
  simp only [linear,eval_finsetSum,eval_mul,eval_C,eval_map]

theorem linear_map (b : J → k[X]) (f : k →+* R) (x : J → R) (g : R →+* S) :
    (linear b f x).map g = linear b (g.comp f) (g ∘ x) := by
  ext n
  rw [coeff_map,linear_coeff,linear_coeff,map_sum]
  simp only [map_mul,RingHom.comp_apply,Function.comp_apply]

theorem linear_add (b : J → k[X]) (f : k →+* R) (x y : J → R) :
    linear b f (x+y) = linear b f x + linear b f y := by
  simp only [linear,Pi.add_apply,map_add,add_mul,sum_add_distrib]

variable {L : Type*} [Field L] {D : Scale L} {f : k →+* L}

theorem linear_high (b : J → k[X]) (hf : D.Constants f) {x : J → L} {r : ℝ}
    (hx : ∀ j, D.high (x j) r) (n : ℕ) : D.high ((linear b f x).coeff n) r := by
  rw [linear_coeff]
  exact D.sum fun j _ => D.lower (D.mul (hx j) (hf.high _)) (by simp)

theorem linear_read (b : J → k[X]) (x : J → k) (f : k →+* R) :
    (linear b (RingHom.id _) x).map f = linear b f (f ∘ x) := by
  rw [linear_map]
  rfl

theorem linear_scale (b : J → k[X]) (f : k →+* R) (x : J → R) (s : R) (n : ℕ) :
    (linear b f (fun j => s*x j)).coeff n = s * (linear b f x).coeff n := by
  simp only [linear_coeff,mul_sum,mul_assoc]

end BoxMoments.Clustered
