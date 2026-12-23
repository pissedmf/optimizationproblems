module

public import BoxMoments.Families.Open

/-!
# One fixed coefficient list for all tuple powers

Index the nonzero terms in the defining equations by a single finite
list and replace each coefficient by the corresponding variable. This
choice precedes the number of sites, the coefficient grid and the test
degree of the inverse chart.
-/

@[expose] public section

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

abbrev Terms (s : Finset (MvPolynomial ι S.source)) := Σ f : s, ↥f.val.support

theorem list (s : Finset (MvPolynomial ι S.source)) :
    ∃ (P : Parameters S) (g : s → Expression P.k ι), ∀ f, specializeBase P (g f) = f.val := by
  classical
  let e := Fintype.equivFin (Terms s)
  let a : Terms s → S.source := fun t => t.1.val.coeff t.2.val
  let P : Parameters S := ⟨Fintype.card (Terms s),a ∘ e.symm⟩
  let g (f : s) : Expression P.k ι :=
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

def encode : Encoding V :=
  let h := list V.equations
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec⟩

theorem encode_with (w : MvPolynomial ι S.source) :
    ∃ (E : Encoding V) (q : Expression E.P.k ι), specializeBase E.P q = w := by
  classical
  obtain ⟨P,g,hg⟩ := list (insert w V.equations)
  let E : Encoding V :=
    ⟨P,fun f => g ⟨f,mem_insert_of_mem f.property⟩,fun _ => hg _⟩
  exact ⟨E,g ⟨w,mem_insert_self ..⟩,hg _⟩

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
