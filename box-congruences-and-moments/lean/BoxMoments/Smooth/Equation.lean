module

public import BoxMoments.Asymptotic.Translate
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The translated smooth equation

Translations preserve the degree bound and carry the gradient to the
gradient at the translated site. Free coefficient lifts preserve both
the congruence and the residue gradients.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset BoxMoments.Asymptotic BoxMoments.Patch

namespace BoxMoments.Smooth

theorem affine_degree {ι κ R : Type*} [CommSemiring R]
    (f : ι → MvPolynomial κ R) (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial ι R) :
    (eval₂Hom C f P).totalDegree ≤ P.totalDegree := by
  rw [coe_eval₂Hom,eval₂_eq]
  apply totalDegree_finsetSum_le
  intro e he
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans ?_ (le_totalDegree he)
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa [smul_eq_mul] using Nat.mul_le_mul_left (e i) (hf i)

def shift (a b : ℤ) : Form →+* Form :=
  eval₂Hom C (fun i => X i + C (![a,b] i))

theorem shift_degree (a b : ℤ) (G : Form) : (shift a b G).totalDegree ≤ G.totalDegree := by
  refine affine_degree _ (fun i => ?_) _
  exact (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_C]; decide)

theorem shift_partial (a b : ℤ) (G : Form) (i : Fin 2) :
    pderiv i (shift a b G) = shift a b (pderiv i G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hp hq => simp only [_root_.map_add,hp,hq]
  | mul_X P k ih =>
    have he : pderiv i (shift a b (X k)) = shift a b (pderiv i (X k)) := by
      by_cases hk : k = i
      · subst k
        simp [shift]
      · simp [shift,pderiv_X_of_ne hk]
    rw [_root_.map_mul,pderiv_mul,pderiv_mul,_root_.map_add,
      _root_.map_mul,_root_.map_mul,he,ih]

theorem shift_eval (a b : ℤ) {R : Type*} [CommRing R] (x y : R) (G : Form) :
    substitute x y (shift a b G) = substitute (x+a) (y+b) G := by
  suffices (substitute x y).comp (shift a b) = substitute (x+a) (y+b) from
    DFunLike.congr_fun this G
  ext1
  · exact Subsingleton.elim _ _
  · rename_i i
    fin_cases i <;> simp [shift]

theorem shift_sites (B : Problem) {d : ℕ} {γ : ℝ} (h : B.Valid d γ) (z : ℤ × ℤ)
    (hz : z ∈ B.shifted) :
    satisfies B.N (shift B.a B.b B.G) z ∧ smooth B.N (shift B.a B.b B.G) z := by
  have hr := B.restore_mem hz
  constructor
  · simpa only [satisfies,shift_eval,Problem.restore,Int.cast_add] using h.main _ hr
  · intro p hp hn
    obtain ⟨i,hi⟩ := h.regular _ hr p hp hn
    exact ⟨i,by simpa only [shift_partial,shift_eval,Problem.restore,Int.cast_add] using hi⟩

abbrev Slot (d : ℕ) := ↥(square d)

def equation {d : ℕ} (z : Slot d → ℤ) : Form :=
  ∑ e : Slot d, monomial (Finsupp.equivFunOnFinite.symm e.val) (z e)

def table (d : ℕ) (G : Form) (e : Slot d) :=
  G.coeff (Finsupp.equivFunOnFinite.symm e.val)

theorem rebuild {d : ℕ} {G : Form} (h : G.totalDegree ≤ d) : equation (table d G) = G := by
  unfold equation table
  refine (sum_attach (square d) (fun e =>
    monomial (Finsupp.equivFunOnFinite.symm e) (G.coeff (Finsupp.equivFunOnFinite.symm e)))).trans ?_
  exact Grid.poly_coeff (fun _ => d) G (fun i => (degreeOf_le_totalDegree G i).trans h)

end BoxMoments.Smooth
