import BoxMoments.Families.Open

/-!
# One fixed coefficient list for all tuple powers

Index the nonzero terms in the defining equations by a single finite
list and replace each coefficient by the corresponding variable. This
choice precedes the number of sites, the coefficient grid and the test
degree of the inverse chart.
-/

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights Support

variable {ι : Type*} {S : Scale} (V : Fibre S ι)

abbrev Expression (k : ℕ) (ι : Type*) := MvPolynomial ι (MvPolynomial (Fin k) ℤ)

def coefficients (P : Parameters S) := eval₂Hom (Int.castRingHom S.source) P.a

def specializeBase (P : Parameters S) : Expression P.k ι →+* MvPolynomial ι S.source :=
  MvPolynomial.map (coefficients P)

structure Encoding (V : Fibre S ι) where
  P : Parameters S
  equation : V.equations → Expression P.k ι
  exact_eq : ∀ f, specializeBase P (equation f) = f.val

abbrev Terms := Σ f : V.equations, ↥f.val.support

def encode : Encoding V := by
  classical
  let e := Fintype.equivFin (Terms V)
  let a : Terms V → S.source := fun t => coeff t.2.val t.1.val
  let P : Parameters S := ⟨Fintype.card (Terms V),a ∘ e.symm⟩
  let g (f : V.equations) : Expression P.k ι :=
    ∑ d : f.val.support, monomial d.val (X (e ⟨f,d⟩))
  refine ⟨P,g,fun f => ?_⟩
  unfold g
  rw [map_sum]
  refine Eq.trans ?_ f.val.as_sum.symm
  conv_rhs => rw [← Finset.sum_attach]
  apply sum_congr rfl
  intro d _
  rw [specializeBase,map_monomial,coefficients,eval₂Hom_X']
  change monomial d.val (a (e.symm (e ⟨f,d⟩))) = _
  rw [e.symm_apply_apply]

theorem read_coefficients (P : Parameters S) (i : ℕ) :
    (S.read i).comp (coefficients P) = eval (P.values i) := by
  apply ringHom_ext
  · intro z
    simp [coefficients]
  intro j
  simp [coefficients,Parameters.values]

theorem specialize_base (P : Parameters S) (w : Expression P.k ι) (i : ℕ) :
    specialize (specializeBase P w) i = MvPolynomial.map (eval (P.values i)) w := by
  rw [specialize,specializeBase,MvPolynomial.map_map,read_coefficients]

theorem equations_at (D : Encoding V) (i : ℕ) (f : V.equations) :
    specialize f.val i = MvPolynomial.map (eval (D.P.values i)) (D.equation f) := by
  rw [← specialize_base,D.exact_eq]

end BoxMoments.Families
