module

public import BoxMoments.Asymptotic.Polynomial
public import BoxMoments.Counting.Integral

/-!
# The integral path test in two variables
-/

@[expose] public section

noncomputable section

open Polynomial Finset BoxMoments.Curves

namespace BoxMoments.Asymptotic

variable {R T : Type*} [CommRing R] [CommRing T] {D : ℕ}

structure Size (P : R[X][X]) (D : ℕ) : Prop where
  outer : P.natDegree ≤ D
  inner : ∀ j, (P.coeff j).natDegree ≤ D

theorem has_size (P : R[X][X]) : ∃ D, Size P D := by
  refine ⟨max P.natDegree (P.support.sup fun j => (P.coeff j).natDegree),le_max_left _ _,?_⟩
  intro j
  by_cases h : j ∈ P.support
  · exact (le_sup (f := fun j => (P.coeff j).natDegree) h).trans (le_max_right _ _)
  rw [notMem_support_iff.mp h,natDegree_zero]
  exact Nat.zero_le _

theorem Size.map {P : R[X][X]} (h : Size P D) (φ : R →+* T) :
    Size (changeBase φ P) D := by
  refine ⟨natDegree_map_le.trans h.outer,fun j => ?_⟩
  rw [changeBase,coe_mapRingHom,coeff_map,coe_mapRingHom]
  exact natDegree_map_le.trans (h.inner j)

def pair {A : Type*} (p : A × A) : Fin 2 → A := ![p.1,p.2]

theorem pair_inj {A : Type*} : Function.Injective (pair (A := A)) := by
  intro x y he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

abbrev square (D : ℕ) := Grid.rect (fun _ : Fin 2 => D)

def array (P : ℤ[X][X]) : Coeff (Fin 2) ℤ := fun e => (P.coeff (e 1)).coeff (e 0)

theorem square_eq (D : ℕ) :
    square D = ((range (D+1)) ×ˢ range (D+1)).image (fun z => pair z.swap) := by
  ext e
  rw [Grid.mem_rect,mem_image]
  constructor
  · intro h
    exact ⟨(e 1,e 0),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h 1)),
      mem_range.mpr (Nat.lt_succ_of_le (h 0))⟩,by funext i; fin_cases i <;> rfl⟩
  · rintro ⟨⟨a,b⟩,h,rfl⟩ i
    simp only [mem_product,mem_range,Nat.lt_succ_iff] at h
    fin_cases i
    · exact h.2
    · exact h.1

theorem eval_pair {P : ℤ[X][X]} (h : Size P D) (z : Fin 2 → R) :
    Path.integralValue (square D) (array P) z =
      eval₂ (eval₂RingHom (Int.castRingHom R) (z 0)) (z 1) P := by
  rw [Path.integralValue,Grid.value,square_eq,sum_image,sum_product,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h.outer)]
  · refine sum_congr rfl fun i _ => ?_
    rw [coe_eval₂RingHom,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h.inner i)),sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two,← mul_assoc]
    rfl
  · exact (pair_inj.comp Prod.swap_injective).injOn

theorem eval_pair_int {P : ℤ[X][X]} (h : Size P D) (z : Fin 2 → ℤ) :
    Path.integralValue (square D) (array P) z = P.evalEval (z 0) (z 1) := by
  rw [eval_pair h,← eval₂_evalRingHom]
  rfl

theorem along_polynomials (φ : R →+* T) (u v : T[X]) (P : R[X][X]) :
    eval₂ (eval₂RingHom (C.comp φ) u) v P = aevalAeval u v (changeBase φ P) := by
  suffices (eval₂RingHom (eval₂RingHom (C.comp φ) u) v) =
      (aevalAeval (R := T) u v).toRingHom.comp (changeBase φ) from DFunLike.congr_fun this P
  ext <;> simp [changeBase,algebraMap_eq]

theorem eval_pair_geo {P : ℤ[X][X]} (h : Size P D) (z : Fin 2 → Geo[X]) :
    Path.integralValue (square D) (array P) z =
      aevalAeval (z 0) (z 1) (changeBase (Int.castRingHom Geo) P) := by
  rw [eval_pair h,← along_polynomials]
  have he : Int.castRingHom Geo[X] = C.comp (Int.castRingHom Geo) := Subsingleton.elim _ _
  rw [he]

theorem vertical (φ : R →+* T) (x : R) (v : T[X]) (P : R[X][X]) :
    aevalAeval (C (φ x)) v (changeBase φ P) =
      ((P.map (evalRingHom x)).map φ).comp v := by
  suffices (aevalAeval (R := T) (C (φ x)) v).toRingHom.comp (changeBase φ) =
      (compRingHom v).comp ((mapRingHom φ).comp (mapRingHom (evalRingHom x))) from
    DFunLike.congr_fun this P
  ext <;> simp [changeBase,algebraMap_eq,compRingHom]

theorem vertical_exclusion {P : ℤ[X][X]} {x : ℤ} {j : ℕ} {v : Geo[X]}
    (hg : (P.coeff j).eval x ≠ 0)
    (he : aevalAeval (C (x : Geo)) v (changeBase (Int.castRingHom Geo) P) = 0)
    (hv : 0 < v.natDegree) : False := by
  rw [show (x : Geo) = Int.castRingHom Geo x from rfl,vertical,comp_eq_zero_iff] at he
  rcases he with h|h
  · have hh := congrArg (fun p : Geo[X] => p.coeff j) h
    simp only [coeff_map,coeff_zero,coe_evalRingHom,Int.coe_castRingHom,Int.cast_eq_zero] at hh
    exact hg hh
  · rw [h.2,natDegree_C] at hv
    exact lt_irrefl _ hv

end BoxMoments.Asymptotic
