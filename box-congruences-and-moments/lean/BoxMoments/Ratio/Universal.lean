module

public import BoxMoments.Ratio.Ideals

/-!
# A polynomial identity on the coefficient space

The two families of variables record the coefficients of a generic
pair of polynomials. All the elements occurring in the identity have
finite support. A power of the two constant coefficients clears any
denominators introduced by working on the open set where both are units.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Pairing.Local.Ratio

abbrev CoeffRing := MvPolynomial (Bool × ℕ) ℤ

def genericPoly (b : Bool) (m : ℕ) : CoeffRing[X] :=
  ∑ i ∈ range (m+1), C (MvPolynomial.X (b,i)) * X^i

def specialize (F G : ℤ[X]) : CoeffRing →+* ℤ :=
  MvPolynomial.eval fun u => if u.1 then G.coeff u.2 else F.coeff u.2

theorem specialize_left (F G : ℤ[X]) :
    (genericPoly false F.natDegree).map (specialize F G) = F := by
  symm
  simpa only [genericPoly,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
    map_X,specialize,MvPolynomial.eval_X,Bool.false_eq_true,ite_false]
    using as_sum_range_C_mul_X_pow F

theorem specialize_right (F G : ℤ[X]) :
    (genericPoly true G.natDegree).map (specialize F G) = G := by
  symm
  simpa only [genericPoly,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
    map_X,specialize,MvPolynomial.eval_X,ite_true] using as_sum_range_C_mul_X_pow G

variable {R : Type*} [CommRing R] {p m n f g i j : ℕ}

def element (m n b c L e : ℕ) (P : ℤ[X]) (F G : R[X]) :=
  (F.coeff 0 * G.coeff 0)^e *
  (L * F.coeff m * G.coeff n * hom P (topPair m n b c F G).1 (topPair m n b c F G).2)

theorem hom_map (φ : R →+* ℤ) (P : ℤ[X]) (x y : R) :
    φ (hom P x y) = hom P (φ x) (φ y) := by
  simp [hom]

theorem element_eval (φ : R →+* ℤ) (P : ℤ[X]) (F G : R[X]) (b c L e : ℕ)
    (hm : (F.map φ).natDegree = m) (hn : (G.map φ).natDegree = n) :
    φ (element m n b c L e P F G) =
      ((F.map φ).coeff 0 * (G.map φ).coeff 0)^e *
      (L * (F.map φ).leadingCoeff * (G.map φ).leadingCoeff *
        hom P (full b c (F.map φ) (G.map φ)).1 (full b c (F.map φ) (G.map φ)).2) := by
  simp only [element,topPair,full,leadingCoeff,hm,hn,_root_.map_mul,_root_.map_pow,
    _root_.map_natCast,hom_map,coeff_map]

/-- The alternative geometric argument of §10.8 uses
integral dependence on an ideal in an integer polynomial ring. -/
def Identity (m n : ℕ) (P : ℤ[X]) (L e : ℕ) : Prop :=
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  let F := genericPoly false m
  let G := genericPoly true n
  IntegralOver (budgetIdeal m n b c P.natDegree F G) (element m n b c L e P F G)

theorem Identity.divides {P : ℤ[X]} {L e : ℕ} (h : Identity m n P L e) :
    Divisibility m n P L := by
  intro p f g i j hp F G hc
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  let φ := specialize F G
  let U := genericPoly false m
  let V := genericPoly true n
  have hu : U.map φ = F := by unfold U; rw [← hc.first]; exact specialize_left F G
  have hv : V.map φ = G := by unfold V; rw [← hc.second]; exact specialize_right F G
  have hh : Conditions p m n f g i j (U.map φ) (V.map φ) := by rwa [hu,hv]
  have he := IntegralOver.dvd h hp φ (ideal_le φ b c P.natDegree hh)
  change (p : ℤ)^(i+j+min (f*b) (g*c)*P.natDegree) ∣ φ (element m n b c L e P U V) at he
  rw [element_eval φ P U V b c L e hh.first hh.second,hu,hv] at he
  have h0 := ((hc.unitF.mul hc.unitG hp).pow hp e)
  have ht := cancel_at (b := 0) hp h0 (by rw [sub_zero]; exact he)
  rwa [sub_zero] at ht

end BoxMoments.Pairing.Local.Ratio
