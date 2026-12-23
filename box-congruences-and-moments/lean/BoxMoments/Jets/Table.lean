module

public import BoxMoments.Jets.Weights
public import BoxMoments.Cluster.Products

/-!
# A simultaneous table of Taylor coefficients

The entries of the original displacement have weight K. The entries
of order h, for 1 ≤ h ≤ K, have weight h. Thus every higher coefficient
can be reconstructed with a positive power of the scaling parameter.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Jets

variable {k σ J ι : Type*} [Field k] {K : ℕ}

abbrev Slots (σ J ι : Type*) (K : ℕ) := σ ⊕ J × ι × Fin K
abbrev Rows (k σ J ι : Type*) [Field k] := J → ι → ℕ → ((σ → k) →ₗ[k] k)

def weight : Slots σ J ι K → ℕ
  | .inl _ => K
  | .inr (_,_,l) => l.val + 1

theorem weight_pos (hK : 0 < K) (j : Slots σ J ι K) : 0 < weight j := by
  cases j
  · exact hK
  exact Nat.succ_pos _

def table (A : Rows k σ J ι) (K : ℕ) (x : σ → k) : Slots σ J ι K → k
  | .inl s => x s
  | .inr (p,i,h) => A p i (h.val + 1) x

theorem injective (A : Rows k σ J ι) (K : ℕ) : Function.Injective (table A K) :=
  fun _ _ h => funext fun s => congrFun h (.inl s)

def base (y : Slots σ J ι K → k) := fun s => y (.inl s)

variable [Fintype σ]

open Classical in
def form (f : (σ → k) →ₗ[k] k) : MvPolynomial (Option (Slots σ J ι K)) k :=
  ∑ s, X (some (.inl s)) * C (f (Pi.single s 1))

theorem form_eq (f : (σ → k) →ₗ[k] k) (z : Option (Slots σ J ι K) → k) :
    eval z (form f) = f (fun s => z (some (.inl s))) := by
  classical
  let x := fun s => z (some (.inl s))
  have he : ∑ s, x s • (Pi.single s (1:k) : σ → k) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ s, x s • (Pi.single s (1:k) : σ → k)) := by simp [form,x]
    _ = _ := by rw [he]

theorem form_scaled (f : (σ → k) →ₗ[k] k) (A : Rows k σ J ι) (K : ℕ)
    (t : k) (x : σ → k) :
    eval (scale weight t (table A K x)) (form f) = t^K * f x := by
  rw [form_eq]
  exact f.map_smul (t^K) x

def detects (A : Rows k σ J ι) (K : ℕ) : Prop :=
  ∀ x, (∀ p i l, l ≤ K → A p i l x = 0) → x = 0

end BoxMoments.Jets
