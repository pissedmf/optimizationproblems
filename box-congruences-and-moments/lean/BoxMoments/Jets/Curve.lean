module

public import BoxMoments.Jets.Finite
public import BoxMoments.Poles.Divisor

/-!
# Simultaneous jets of bounded rational functions

All coefficients and bases are regular at the selected points. They
belong to one subalgebra of the function field. The Taylor maps at
the points are algebra homomorphisms. Vanishing of the first l terms
of a nonzero function implies order at least l.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Jets

open Poles Dimension

structure CurveData (k F α ι : Type*) [Field k] [Field F] [Algebra k F] where
  curve : Curve k F α
  R : Subalgebra k F
  n : ι → ℕ
  b : ∀ i, Fin (n i) → R
  B : ι → α →₀ ℕ
  independent : ∀ (x : Vector n k) i,
    value (fun i j => (b i j : F)) x i = 0 → x i = 0
  bounded : ∀ (x : Vector n k) i, curve.bounded (B i) (value (fun i j => (b i j : F)) x i)
  m : ℕ
  q : Fin m ↪ α
  expansion : Fin m → R →ₐ[k] PowerSeries k
  orders : ∀ p (u : R) l, (u : F) ≠ 0 →
    (∀ n < l, PowerSeries.coeff n (expansion p u) = 0) →
    (l:ℤ) ≤ (curve.place (q p)).ord (u : F)
  count : ℕ
  E : Fin count → MvPolynomial ι R
  a : Variables n → k

namespace CurveData

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] (D : CurveData k F α ι)

def linear (i : ι) : (Variables D.n → k) →ₗ[k] D.R :=
  ∑ j : Fin (D.n i), (LinearMap.proj (R := k) (φ := fun _ : Variables D.n => k)
    ⟨i,j⟩).smulRight (D.b i j)

def sections (x : Variables D.n → k) := fun i => D.linear i x

def basis : BasisData D.n F := fun i j => D.b i j

theorem coe (x : Variables D.n → k) (i : ι) :
    (D.sections x i : F) = value D.basis (unpack x) i := by
  change D.R.val (D.linear i x) = _
  simp [linear,LinearMap.sum_apply,map_sum,value,basis,unpack,Algebra.smul_def]

def rows : Rows k (Variables D.n) (Fin D.m) ι :=
  fun p i l => (PowerSeries.coeff l).comp ((D.expansion p).toLinearMap.comp (D.linear i))

theorem expansion_eq (x : Variables D.n → k) (p : Fin D.m) (i : ι) :
    source D.rows x p i = D.expansion p (D.sections x i) := by
  ext n
  rw [source,PowerSeries.coeff_mk]
  rfl

def locus := {x | ∀ j, eval (D.sections x) (D.E j) = 0}

def free (K : ℕ) := ∀ (p : Fin D.m) (u : ι → Polynomial k),
  (∀ i, (u i).natDegree ≤ K) →
  (∀ i, (u i).eval 0 = PowerSeries.constantCoeff (D.expansion p (D.sections D.a i))) →
  (∀ j, eval₂Hom ((Polynomial.C.comp PowerSeries.constantCoeff).comp
    (D.expansion p).toRingHom) u (D.E j) = 0) → ∀ i, (u i).natDegree = 0

def system {K : ℕ} (h : D.free K) : System D.rows K D.a D.locus (Fin D.count) where
  Q p j := MvPolynomial.map (D.expansion p).toRingHom (D.E j)
  holds x hx p j := by
    have he := congrArg (D.expansion p).toRingHom (hx j)
    change (D.expansion p).toRingHom (eval₂Hom (RingHom.id _) (D.sections x) (D.E j)) =
      (D.expansion p).toRingHom 0 at he
    rw [map_eval₂Hom,map_zero] at he
    rw [eval_map,show source D.rows x p = fun i => D.expansion p (D.sections x i)
      from funext (D.expansion_eq x p)]
    exact he
  free p u hu hi he := h p u hu (fun i => by
    rw [hi,← PowerSeries.coeff_zero_eq_constantCoeff]; rfl)
    (fun j => by simpa only [eval₂Hom_map_hom] using he j)

end CurveData

end BoxMoments.Jets
