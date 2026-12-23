module

public import BoxMoments.Cluster.Freeze

/-!
# Error for a polynomial with varying coefficients
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.Cluster

open Witness Systems

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
  {Λ : Finset (ι → ℕ)} {b δ : ℝ} {D : Orders R}

def degree (Λ : Finset (ι → ℕ)) := Λ.sup (fun e => ∑ i, e i)

def value (c : Entries Λ → R) (j : Λ) (x : ι → R) :=
  ∑ e : Λ, c (j,e) * monomials Λ x e

theorem map_value (f : R →+* S) (c : Entries Λ → R) (j : Λ) (x : ι → R) :
    f (value c j x) = value (f ∘ c) j (f ∘ x) := by
  simp [value,monomials,map_sum,map_prod]

theorem close_value {c c' : Entries Λ → R} {x x' : ι → R} (hb : 0 ≤ b)
    (hc : ∀ k, D.Close δ (-b) (c k) (c' k)) (hx : ∀ i, D.Close δ (-b) (x i) (x' i))
    (j : Λ) : D.Close δ (-((degree Λ : ℝ)+1)*b) (value c j x) (value c' j x') := by
  apply Orders.close_sum
  intro e _
  have hm := Orders.close_prod (I := univ) (fun i _ => (hx i).pow (e.val i))
  rw [← sum_mul,← Nat.cast_sum] at hm
  apply ((hc (j,e)).mul hm).lower
  have hh : ((∑ i, e.val i : ℕ) : ℝ) ≤ degree Λ := Nat.cast_le.mpr (le_sup e.property)
  linarith [mul_le_mul_of_nonneg_right hh hb]

def params (c : Entries Λ → R) (x : ι → R) : Base Λ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim c x)

omit [Fintype ι] in
theorem param_coeff (c : Entries Λ → R) (x : ι → R) (k : Entries Λ) :
    Witness.coeff (params c x) k = c k := by
  simp [Witness.coeff,params]

omit [Fintype ι] in
theorem param_point (c : Entries Λ → R) (x : ι → R) (i : ι) :
    point (params c x) i = x i := by
  simp [point,params]

theorem frozen_value {K : ℕ} (c : Entries Λ → R) (x : ι → R) (a : Path.Slots ι K → R)
    (j : Λ) : (eqn (params c x) j (Path.paths a) : PowerSeries R) =
      value (C ∘ c) j (fun i => (Path.paths a i : PowerSeries R)) := by
  change Polynomial.coeToPowerSeries.ringHom (eqn (params c x) j (Path.paths a)) = _
  unfold eqn
  simp only [param_coeff]
  rw [show (∑ e : Λ, Polynomial.C (c (j,e)) * monomials Λ (Path.paths a) e) =
    value (Polynomial.C ∘ c) j (Path.paths a) from rfl,map_value]
  have he : Polynomial.coeToPowerSeries.ringHom ∘ (Polynomial.C ∘ c) = C ∘ c :=
    funext fun e => Polynomial.coe_C (c e)
  rw [he]
  rfl

end BoxMoments.Cluster
