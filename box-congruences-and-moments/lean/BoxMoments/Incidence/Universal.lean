module

public import BoxMoments.Smooth.Height

/-!
# One universal equation per site

The variables consist of the shared coefficients and two independent
coordinates per site. Holding all but the i-th site fixed commutes
with both derivatives in that site's variables.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Incidence

open Smooth Patch

variable {d r : ℕ}

abbrev Vars (d r : ℕ) := Variables (Slot d) (Fin r)
abbrev Ambient (d r : ℕ) := MvPolynomial (Vars d r) ℤ

def site (d : ℕ) (i : Fin r) (k : Fin 2) : Vars d r := .inr (i,k)

def equations (d r : ℕ) (i : Fin r) : Ambient d r :=
  ∑ e : Slot d, X (.inl e) *
    rename (site d i) (monomial (Finsupp.equivFunOnFinite.symm e.val) 1)

def coords (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) : Vars d r → ℤ :=
  Sum.elim c (fun j => ![(x j.1).1,(x j.1).2] j.2)

def line (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ) (i : Fin r) : Ambient d r →+* Form :=
  eval₂Hom C (Sum.elim (fun e => C (c e)) (fun j =>
    if j.1 = i then X j.2 else C (coords c x (.inr j))))

variable (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ)

theorem line_self (i : Fin r) (P : Form) : line c x i (rename (site d i) P) = P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [line]
  | add f g h k => rw [_root_.map_add,_root_.map_add,h,k]
  | mul_X f j h =>
    rw [_root_.map_mul,_root_.map_mul,h]
    simp [line,site]

theorem line_equation (i : Fin r) : line c x i (equations d r i) = equation c := by
  rw [equations,map_sum,equation]
  apply sum_congr rfl
  intro e _
  rw [_root_.map_mul,line_self]
  have h : line c x i (X (.inl e)) = C (c e) := by simp [line]
  rw [h,C_mul_monomial,mul_one]

theorem line_other {i j : Fin r} (h : i ≠ j) (P : Form) :
    line c x i (rename (site d j) P) = C (substitute (x j).1 (x j).2 P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [line]
  | add f g hf hg => rw [_root_.map_add,_root_.map_add,hf,hg,_root_.map_add,_root_.map_add]
  | mul_X f k hf =>
    rw [_root_.map_mul,_root_.map_mul,hf,_root_.map_mul,_root_.map_mul]
    simp [line,site,coords,h.symm,substitute]

theorem line_partial (i : Fin r) (k : Fin 2) (P : Ambient d r) :
    line c x i (pderiv (site d i k) P) = pderiv k (line c x i P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [line]
  | add f g hf hg => simp only [_root_.map_add,hf,hg]
  | mul_X f j hf =>
    have hj : line c x i (pderiv (site d i k) (X j)) = pderiv k (line c x i (X j)) := by
      rcases j with e|⟨j,l⟩
      · simp [line,site,pderiv_X]
      by_cases he : j = i
      · subst j
        simp [line,site,pderiv_X,Pi.single_apply,apply_ite]
      simp [line,site,pderiv_X,he]
    rw [pderiv_mul,_root_.map_add,_root_.map_mul,_root_.map_mul,hj,hf,_root_.map_mul,pderiv_mul]

theorem line_eval (i : Fin r) (P : Ambient d r) :
    substitute (x i).1 (x i).2 (line c x i P) = eval (coords c x) P := by
  suffices h : (substitute (x i).1 (x i).2).comp (line c x i) = eval (coords c x) from
    DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [line]
  rintro (e|⟨j,k⟩)
  · simp [line,coords]
  by_cases he : j = i
  · subst j
    simp [line,coords,substitute]
  simp [line,coords,he]

end BoxMoments.Incidence
