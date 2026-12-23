module

public import BoxMoments.Families.Parameters

/-!
# Relative equations and one-site opens in the total coordinate ring

The same expressions in the base coordinates cut out each projected
tuple. Reading them at the tuple is polynomial substitution, including
after specialization at an integer parameter.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights Support

variable {ι κ A : Type*} {S : Scale} {r : ℕ} {V : Fibre S ι} (P : Parameters S)
  [CommRing A]

def parameter (j : Fin P.k) : P.Variables r ι κ := .inl (.inl j)

def site (j : Fin r) (i : ι) : P.Variables r ι κ := .inr (j,i)

def insertAt (j : Fin r) : Expression P.k ι →+* MvPolynomial (P.Variables r ι κ) ℤ :=
  eval₂Hom (rename (parameter P)).toRingHom (X ∘ site P j)

theorem evaluate_insert (b : Fin P.k → A) (x : Fin r → ι → A) (c : κ → A)
    (w : Expression P.k ι) (j : Fin r) :
    eval₂Hom (Int.castRingHom A) (put P b x c) (insertAt P j w) =
      eval₂Hom (eval₂Hom (Int.castRingHom A) b) (x j) w := by
  let g := eval₂Hom (Int.castRingHom A) (put P b x c)
  have eq : g.comp (rename (parameter P)).toRingHom = eval₂Hom (Int.castRingHom A) b := by
    apply ringHom_ext
    · intro n
      simp [g]
    intro l
    simp [g,parameter,put]
  change g (eval₂Hom _ _ w) = _
  rw [map_eval₂Hom,eq]
  simp [g,site,put]

theorem reduced_insert (a : S.source →+* A) (x : Fin r → ι → A) (c : κ → A)
    (w : Expression P.k ι) (j : Fin r) :
    atTuple (map a (integralize P (insertAt P j w))) x c =
      eval (x j) (map a (specializeBase P w)) := by
  have he : a.comp (coefficients P) = eval₂Hom (Int.castRingHom A) (a ∘ P.a) := by
    apply ringHom_ext
    · intro n
      simp [coefficients]
    intro k
    simp [coefficients]
  rw [read_integral,evaluate_insert,specializeBase,MvPolynomial.map_map,he,eval_map]
  rfl

namespace Model

variable {P} (M : Model V P r κ)

theorem equations (E : Encoding V) (M : Model V E.P r κ) (j : Fin r) (f : V.equations) :
    M.A.poly (insertAt E.P j (E.equation f)) = 0 := by
  by_contra hn
  obtain ⟨x,c,hx,h⟩ := (M.lives _).mp hn
  rw [reduced_insert,E.exact_eq] at h
  exact h (hx j _ (Ideal.subset_span ⟨f.val,f.property,rfl⟩))

theorem remains (w : Expression P.k ι) (j : Fin r) :
    M.A.poly (insertAt P j w) ≠ 0 ↔ map S.reduce (specializeBase P w) ∉ V.ideal := by
  rw [M.lives]
  constructor
  · rintro ⟨x,c,hx,h⟩ he
    rw [reduced_insert] at h
    exact h (hx j _ he)
  intro hn
  obtain ⟨z,hz,h⟩ := site_nonzero V hn
  exact ⟨fun _ => z,0,fun _ => hz,by rw [reduced_insert]; exact h⟩

end Model

end BoxMoments.Families
