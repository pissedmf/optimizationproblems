module

public import BoxMoments.Triangles.Leading
public import BoxMoments.Patches.Pair

/-!
# Planar equations from a single edge

The right input can be rescaled by any factor prime to the
modulus. The first input can be an arbitrary integral polynomial.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch MvPolynomial

def rescale {R : Type*} [CommRing R] (a : ℤ) (n : ℕ) (x : R) := (a:R)+(n:R)*x

variable {m n l r p d : ℕ} {R : Type*} [CommRing R] {a b : ℤ} {E : SiteSet}

theorem scale_degree (a : ℤ) (n : ℕ) (i : Fin 2) :
    (rescale a n (X i:Form)).totalDegree ≤ 1 := by
  have he : (n:Form) = C (n:ℤ) := by simp
  rw [rescale,Edge.form_cast,he]
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C]
  exact max_le (by decide) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add]))

theorem scale_deriv (a : ℤ) (n : ℕ) :
    pderiv 1 (rescale a n (X 0:Form)) = 0 := by
  have he : (n:Form) = C (n:ℤ) := by simp
  rw [rescale,Edge.form_cast,he,map_add,pderiv_C,Derivation.leibniz,pderiv_C,
    pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  simp

namespace Edge

variable (e : Edge m)

theorem reg_right {U V : Form} (hu : pderiv 1 U = 0) (hv : pderiv 1 V = (r:Form))
    (hc : r.Coprime m) (hp : p.Prime) (hm : p ∣ m) (z : ℤ × ℤ) :
    RegularAt p (e.value U V) z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hb,he⟩ := e.regular p hp hm
  have hr := (ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right hm)
  refine ⟨1,?_⟩
  simp only [value,form_cast,map_add,pderiv_C,Derivation.leibniz,smul_eq_mul,hu,hv,
    _root_.map_mul,map_natCast,substitute_C,he,mul_zero,zero_mul,add_zero,zero_add]
  exact (hb.mul hr).ne_zero

def scaled (a b : ℤ) (l r : ℕ) : Form :=
  e.value (rescale a l (X 0)) (rescale b r (X 1))

theorem at_scaled (x y : R) :
    substitute x y (e.scaled a b l r) = e.value (rescale a l x) (rescale b r y) := by
  rw [scaled,e.map]
  simp only [rescale,map_add,_root_.map_mul,map_intCast,map_natCast,substitute_first,
    substitute_second]

theorem scaled_good (hc : r.Coprime m)
    (h : ∀ z ∈ E, e.Solves (rescale a l z.1) (rescale b r z.2)) :
    Good m 2 E (e.scaled a b l r) := by
  refine ⟨e.degree (scale_degree _ _ _) (scale_degree _ _ _),?_,?_⟩
  · exact fun z hz => satisfies_iff.mpr (by rw [at_scaled]; exact h z hz)
  intro p hp hm z _
  apply e.reg_right (scale_deriv _ _) _ hc hp hm z
  have he : (r:Form) = MvPolynomial.C (r:ℤ) := by simp
  rw [rescale,form_cast,he,map_add,pderiv_C,Derivation.leibniz,pderiv_C,pderiv_X_self]
  simp

def plain : Form := e.value (X 0) (X 1)

theorem at_plain (x y : R) : substitute x y e.plain = e.value x y := by
  rw [plain,e.map,substitute_first,substitute_second]

theorem plain_good (h : ∀ z ∈ E, e.Solves z.1 z.2) : Good m 2 E e.plain := by
  refine ⟨e.degree (by simp) (by simp),?_,?_⟩
  · exact fun z hz => satisfies_iff.mpr (by rw [at_plain]; exact h z hz)
  exact fun _ hp hm z _ => e.reg_right (pderiv_X_of_ne (by decide)) (by simp)
    (Nat.coprime_one_left _) hp hm z

open Polynomial in
def overLine (P : ℤ[X]) : Form := e.value (line P) (MvPolynomial.X 1)

open Polynomial in
theorem at_line (P : ℤ[X]) (f : ℤ[X] →+* R) (y : R) :
    substitute (f Polynomial.X) y (e.overLine P) = e.value (f P) y := by
  rw [overLine,e.map,line_apply,substitute_second]

open Polynomial in
theorem line_good {P : ℤ[X]} (hd : 1 ≤ d) (hp : P.natDegree ≤ d)
    (h : ∀ z ∈ E, e.Solves (P.eval z.1) z.2) : Good m (2*d) E (e.overLine P) := by
  refine ⟨?_,?_,fun _ hp' hm z _ =>
    e.reg_right (line_deriv _) (by simp) (Nat.coprime_one_left _) hp' hm z⟩
  · have hn := (line_degree _).trans hp
    have hk (b : ℤ) (F : Form) : ((b:Form)*F).totalDegree ≤ F.totalDegree :=
      (totalDegree_mul _ _).trans (by rw [form_cast,totalDegree_C,zero_add])
    have hy : (MvPolynomial.X (1:Fin 2):Form).totalDegree ≤ d := by rw [totalDegree_X]; exact hd
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((hk _ _).trans (hn.trans (by omega))) ((hk _ _).trans (hy.trans (by omega)))))
      ((totalDegree_mul _ _).trans ((Nat.add_le_add ((hk _ _).trans hn) hy).trans (by omega))))
  intro z hz
  have ht := e.at_line P (evalRingHom z.1) z.2
  have hex : evalRingHom z.1 Polynomial.X = z.1 := eval_X
  rw [hex] at ht
  exact satisfies_iff.mpr (by rw [ht]; exact h z hz)

end Edge

end BoxMoments.Periods
