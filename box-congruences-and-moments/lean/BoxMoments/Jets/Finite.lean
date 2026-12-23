module

public import BoxMoments.Jets.Equations
public import BoxMoments.Dimension.Tests

/-!
# The cut obtained by fixing the values at all marked points

The equations may have any finite support and may differ at different
points. The argument uses just one nonzero entry of the joint table.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets

variable {k σ J ι κ : Type*} [Field k] {K : ℕ} {A : Rows k σ J ι}
    {V : Set (σ → k)} {a : σ → k}

def fixed (A : Rows k σ J ι) (a : σ → k) (V : Set (σ → k)) :=
  {x ∈ V | ∀ p i, A p i 0 x = A p i 0 a}

structure System (A : Rows k σ J ι) (K : ℕ) (a : σ → k) (V : Set (σ → k)) (κ : Type*) where
  Q : J → κ → MvPolynomial ι (PowerSeries k)
  holds : ∀ x ∈ V, ∀ p j, eval (source A x p) (Q p j) = 0
  free : ∀ (p : J) (u : ι → Polynomial k), (∀ i, (u i).natDegree ≤ K) →
    (∀ i, (u i).eval 0 = A p i 0 a) →
    (∀ j, eval₂Hom (Polynomial.C.comp PowerSeries.constantCoeff) u (Q p j) = 0) →
    ∀ i, (u i).natDegree = 0

variable [Fintype σ] [Fintype J] [Fintype ι] [IsAlgClosed k]

theorem System.finite (D : System A K a V κ) (hk : 0 < K) (hd : detects A K) :
    (fixed A a V).Finite := by
  let S := {x | a+x ∈ fixed A a V}
  have hz (x) (hx : x ∈ S) (p) (i) : A p i 0 x = 0 := by
    have hh := hx.2 p i
    rw [map_add] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  by_contra hi
  have hs : S.Infinite := by
    intro hf
    apply hi
    apply (hf.image (a+·)).subset
    intro x hx
    refine ⟨x-a,?_,add_sub_cancel _ _⟩
    change a + (x-a) ∈ fixed A a V
    rwa [add_sub_cancel]
  obtain ⟨y,hy⟩ := boundary (weight_pos hk) (hs.image (injective A K).injOn)
  obtain ⟨p,i,l,hl⟩ := survives hy hz hd
  have hb := D.free p (Path.paths (path A a p y)) (Path.paths_degree _) (by
    intro j
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Path.paths_coeff _ _ (0 : Fin (K+1))) (fun j =>
      equation hy hz a p (D.Q p j) (fun _ hx => D.holds _ hx.1 p j)) i
  exact hl ((Path.paths_constant _ _).mp hb l)

open Classical in
def test (A : Rows k σ J ι) (a : σ → k) (j : ι × J) : MvPolynomial σ k :=
  (∑ s, X s * C (A j.2 j.1 0 (Pi.single s 1))) - C (A j.2 j.1 0 a)

omit [Fintype J] [Fintype ι] [IsAlgClosed k] in
theorem test_eq (j : ι × J) (x : σ → k) :
    eval x (test A a j) = 0 ↔ A j.2 j.1 0 x = A j.2 j.1 0 a := by
  classical
  have he : ∑ s, x s • (Pi.single s (1:k) : σ → k) = x := by
    ext t
    simp [Finset.sum_apply,Pi.single_apply]
  have hh := congrArg (A j.2 j.1 0) he
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simp only [test,map_sub,map_sum,map_mul,eval_X,eval_C,hh,sub_eq_zero]

def System.tests (D : System A K a V κ) (hk : 0 < K) (hd : detects A K) :
    Dimension.Tests V a (ι × J) where
  eqn := test A a
  initial j := (test_eq j _).mpr rfl
  finite := (D.finite hk hd).subset fun _ h =>
    ⟨h.1,fun p i => (test_eq (i,p) _).mp (h.2 _)⟩

end BoxMoments.Jets
