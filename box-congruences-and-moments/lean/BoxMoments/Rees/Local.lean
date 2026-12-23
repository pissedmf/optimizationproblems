module

public import BoxMoments.Divisors.Monic
public import BoxMoments.Ratio.Boundary

/-!
# Keeping both leading terms on one coefficient space

A common factor w is divided out of both powers. At a height-one
prime where the product of leading coefficients has insufficient order,
the local differential argument forces the quotient of the remaining
two terms to be a unit, whichever way the divisibility initially goes.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Rees

open Divisors Pairing.Local.Ratio

variable {R S : Type*} [CommRing R] [CommRing S] {m n b c d : ℕ}
  {F G : R[X]} {x y u v w : R}

structure Scaled (m n b c : ℕ) (F G : R[X]) (x y u v w : R) : Prop where
  left : F.natDegree ≤ m
  right : G.natDegree ≤ n
  highF : Levels u F
  highG : Levels u G
  highFG : Levels v (F*G)
  eqF : F.coeff m ^ b = w*x
  eqG : G.coeff n ^ c = w*y

theorem Scaled.map (h : Scaled m n b c F G x y u v w) (φ : R →+* S) :
    Scaled m n b c (F.map φ) (G.map φ) (φ x) (φ y) (φ u) (φ v) (φ w) where
  left := natDegree_map_le.trans h.left
  right := natDegree_map_le.trans h.right
  highF := h.highF.map φ
  highG := h.highG.map φ
  highFG := by rw [← Polynomial.map_mul]; exact h.highFG.map φ
  eqF := by rw [coeff_map,← _root_.map_pow,h.eqF,_root_.map_mul]
  eqG := by rw [coeff_map,← _root_.map_pow,h.eqG,_root_.map_mul]

theorem Scaled.swap (h : Scaled m n b c F G x y u v w) :
    Scaled n m c b G F y x u v w :=
  ⟨h.right,h.left,h.highG,h.highF,by rw [mul_comm]; exact h.highFG,h.eqG,h.eqF⟩

theorem Scaled.directed (h : Scaled m n b c F G x y u v w) {q : R} (hq : x = q*y) :
    Data m n b c F G q u v :=
  ⟨h.left,h.right,h.highF,h.highFG,by rw [h.eqF,h.eqG,hq,mul_left_comm]⟩

def target (m n : ℕ) (F G : R[X]) (x y : R) (P : ℤ[X]) :=
  F.coeff m * G.coeff n * hom P x y

theorem target_map (φ : R →+* S) (m n : ℕ) (F G : R[X]) (x y : R) (P : ℤ[X]) :
    φ (target m n F G x y P) = target m n (F.map φ) (G.map φ) (φ x) (φ y) P := by
  simp [target,hom]

variable [IsDomain R] [Algebra ℚ R] [IsDiscreteValuationRing R]

theorem Scaled.orient (h : Scaled m n b c F G x y u v w)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (ht : u*v ≠ 0)
    (hs : ¬u*v ∣ F.coeff m * G.coeff n) : ∃ q : R, x = q*y := by
  obtain ⟨q,hq|hq⟩ := ValuationRing.cond y x
  · exact ⟨q,by rw [← hq,mul_comm]⟩
  have hy : y = q*x := by rw [← hq,mul_comm]
  have ha : G.coeff n ≠ 0 := by
    intro he
    exact hs (by rw [he,mul_zero]; exact dvd_zero _)
  have hq' : q ≠ 0 := by
    intro he
    exact pow_ne_zero c ha (by rw [h.eqG,hy,he,zero_mul,mul_zero])
  have hu := ((h.swap.directed hy).local_result hd hc hb hq' ht
    (by rwa [mul_comm (G.coeff n)])).1
  obtain ⟨a,ha⟩ := isUnit_iff_dvd_one.mp hu
  exact ⟨a,by rw [hy,← mul_assoc,mul_comm a,← ha,one_mul]⟩

theorem Scaled.at_place (h : Scaled m n b c F G x y u v w)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (ht : u*v ≠ 0) :
    ∃ s, ∀ P, Covers s P → u*v ∣ target m n F G x y P := by
  by_cases hs : u*v ∣ F.coeff m * G.coeff n
  · exact ⟨∅,fun _ _ => dvd_mul_of_dvd_left hs _⟩
  obtain ⟨q,hq⟩ := h.orient hd hb hc ht hs
  have hq' : q ≠ 0 := by
    intro he
    have hf := pow_ne_zero b (left_ne_zero_of_mul
      (show F.coeff m * G.coeff n ≠ 0 from fun hh => hs (hh.symm ▸ dvd_zero _)))
    exact hf (by rw [h.eqF,hq,he,zero_mul,mul_zero])
  obtain ⟨s,hs⟩ := (h.directed hq).at_place hd hb hc hq' ht
  refine ⟨s,fun P hp => ?_⟩
  rw [target,hq,hom_eval,← mul_assoc]
  exact dvd_mul_of_dvd_left (hs P hp) _

end BoxMoments.Rees
