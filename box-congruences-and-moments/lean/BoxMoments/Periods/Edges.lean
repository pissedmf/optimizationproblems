module

public import BoxMoments.Periods.Area
public import BoxMoments.Patches.Batch

/-!
# Edge equations before and after a linear substitution

The two linear terms are units at all relevant primes. The mixed
term has positive valuation, so the gradient modulo each such
prime is constant.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch

structure Edge (m : ℕ) where
  A : ℤ
  B : ℤ
  C : ℤ
  regular : ∀ p : ℕ, p.Prime → p ∣ m →
    IsUnit (A : ZMod p) ∧ IsUnit (B : ZMod p) ∧ (C : ZMod p) = 0

namespace Edge

variable {m p h : ℕ} (e : Edge m) {R : Type*} [CommRing R]

def value (x y : R) := (e.A:R)*x+(e.B:R)*y+(e.C:R)*x*y

theorem map {K : Type*} [CommRing K] (f : R →+* K) (x y : R) :
    f (e.value x y) = e.value (f x) (f y) := by
  simp only [value,map_add,map_mul,map_intCast]

def Solves (x y : R) := (m:R) ∣ e.value x y

theorem Solves.map {e : Edge m} {K : Type*} [CommRing K] (f : R →+* K)
    {x y : R} (h : e.Solves x y) : e.Solves (f x) (f y) := by
  simpa only [Solves,e.map,map_natCast] using map_dvd f (show (m:R) ∣ e.value x y from h)

open MvPolynomial

/-- The equation after inserting two multiples of the first variable. -/
def radial (u v : ℤ) : Form := e.value (MvPolynomial.C u * X 0) (MvPolynomial.C v * X 0)

/-- The equation after inserting a multiple of the first variable at one end. -/
def lateral (u : ℤ) : Form := e.value (MvPolynomial.C u * X 0) (X 1)

theorem at_radial (u v : ℤ) (x y : R) :
    substitute x y (e.radial u v) = e.value ((u:R)*x) ((v:R)*x) := by
  rw [radial,e.map]
  simp only [_root_.map_mul,substitute_C,substitute_first]

theorem at_lateral (u : ℤ) (x y : R) :
    substitute x y (e.lateral u) = e.value ((u:R)*x) y := by
  rw [lateral,e.map]
  simp only [_root_.map_mul,substitute_C,substitute_first,substitute_second]

theorem form_cast (a : ℤ) : (a:Form) = MvPolynomial.C a := by
  exact (map_intCast (MvPolynomial.C : ℤ →+* Form) a).symm

theorem degree {U V : Form} (hu : U.totalDegree ≤ 1) (hv : V.totalDegree ≤ 1) :
    (e.value U V).totalDegree ≤ 2 := by
  have hh (a : ℤ) (P : Form) : ((a:Form)*P).totalDegree ≤ P.totalDegree := by
    rw [form_cast]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add])
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le ((hh _ _).trans (by omega)) ((hh _ _).trans (by omega))))
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((hh _ _).trans hu) hv)))

theorem linear (u : ℤ) : (MvPolynomial.C u * X (0:Fin 2)).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem radial_degree (u v : ℤ) : (e.radial u v).totalDegree ≤ 2 :=
  e.degree (linear u) (linear v)

theorem lateral_degree (u : ℤ) : (e.lateral u).totalDegree ≤ 2 :=
  e.degree (linear u) (by simp)

theorem lateral_regular (hp : p.Prime) (hm : p ∣ m) (u : ℤ) (z : ℤ × ℤ) :
    RegularAt p (e.lateral u) z := by
  have : Nontrivial (ZMod p) := by let : Fact (1 < p) := ⟨hp.one_lt⟩; infer_instance
  obtain ⟨_,hb,hc⟩ := e.regular p hp hm
  refine ⟨1,?_⟩
  simp only [lateral,value,form_cast,map_add,pderiv_C,pderiv_X_self,
    Derivation.leibniz,smul_eq_mul,
    _root_.map_mul,substitute_C,substitute_first,substitute_second,map_one,map_zero,hc]
  simpa using hb.ne_zero

theorem radial_regular (hp : p.Prime) (hm : p ∣ m) (u v : ℤ)
    (h : (e.A:ZMod p)*u+e.B*v ≠ 0) (z : ℤ × ℤ) :
    RegularAt p (e.radial u v) z := by
  have hc := (e.regular p hp hm).2.2
  refine ⟨0,?_⟩
  simp only [radial,value,form_cast,map_add,pderiv_C,pderiv_X_self,Derivation.leibniz,
    smul_eq_mul,_root_.map_mul,substitute_C,substitute_first,map_one,map_zero,hc]
  simpa using h

end Edge

end BoxMoments.Periods
