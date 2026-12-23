module

public import BoxMoments.Incidence.Universal
public import BoxMoments.Incidence.Factor

/-!
# A diagonal Jacobian minor and the gradient open
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Incidence

open Smooth Patch

variable {d r p N : ℕ} {c : Slot d → ℤ} {x : Fin r → ℤ × ℤ}

def select (d : ℕ) (k : Fin r → Fin 2) : Fin r ↪ Vars d r :=
  ⟨fun i => site d i (k i),fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)⟩

def read (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) := eval (coords c x)

def reduce (p : ℕ) (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) :=
  (Int.castRingHom (ZMod p)).comp (read c x)

theorem read_eqn (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) (i : Fin r) :
    read c x (equations d r i) = substitute (x i).1 (x i).2 (equation c) := by
  rw [read,← line_eval c x i,line_equation]

theorem read_own (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) (i : Fin r) (k : Fin 2) :
    read c x (pderiv (site d i k) (equations d r i)) =
      substitute (x i).1 (x i).2 (pderiv k (equation c)) := by
  rw [read,← line_eval c x i,line_partial,line_equation]

theorem read_other (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) {i j : Fin r}
    (h : i ≠ j) (k : Fin 2) :
    read c x (pderiv (site d i k) (equations d r j)) = 0 := by
  rw [read,← line_eval c x i,line_partial,equations,map_sum,map_sum,map_sum]
  apply sum_eq_zero
  intro e _
  rw [_root_.map_mul,line_other c x h]
  rw [show line c x i (X (.inl e)) = C (c e) by simp [line],← _root_.map_mul]
  simp

theorem cast_sub (p : ℕ) (a b : ℤ) (f : Form) :
    (substitute a b f : ZMod p) = substitute (a:ZMod p) (b:ZMod p) f := by
  suffices h : (Int.castRingHom (ZMod p)).comp (substitute a b) =
      substitute (a:ZMod p) (b:ZMod p) from DFunLike.congr_fun h f
  ext1
  · exact Subsingleton.elim _ _
  · rename_i k
    fin_cases k <;> simp

theorem determinant (p : ℕ) (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) (k : Fin r → Fin 2) :
    reduce p c x (minor (equations d r) (select d k)).det =
      ∏ i, substitute ((x i).1 : ZMod p) ((x i).2 : ZMod p) (pderiv (k i) (equation c)) := by
  rw [RingHom.map_det,← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,minor,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,reduce,RingHom.comp_apply]
    exact (congrArg (Int.castRingHom (ZMod p)) (read_own c x i (k i))).trans (cast_sub ..)
  rw [ite_eq_right he,reduce,RingHom.comp_apply]
  exact (congrArg (Int.castRingHom (ZMod p)) (read_other c x he (k i))).trans (map_zero _)

theorem on_open (h : ∀ i, Patch.smooth N (equation c) (x i)) (hp : p.Prime) (hn : p ∣ N) :
    ∃ k : Fin r → Fin 2, reduce p c x (minor (equations d r) (select d k)).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  choose k hk using fun i => h i p hp hn
  refine ⟨k,?_⟩
  rw [determinant]
  exact prod_ne_zero_iff.mpr (fun i _ => hk i)

end BoxMoments.Incidence
