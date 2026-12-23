module

public import BoxMoments.Parameters.Arithmetic

/-!
# Orders before and after clearing a pole

A contact of order m kills the low coefficients of the cleared
equation. A nonzero witness of order at most a has a surviving
coefficient at or below the corresponding shifted cutoff.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Poles.Place.Parameter

open Expansion Systems Witness

variable {k F J : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}
  {T : P.Parameter} {H m a d : ℕ} {x : F} {p : k[X]}

theorem seen (h : T.Trace H (T.t^a*x) p) (hx : x ≠ 0) (ho : P.ord x ≤ d)
    (hh : a+d < H) : ∃ n ≤ a+d, p.coeff n ≠ 0 := by
  by_contra! hn
  have hu := (h.equiv (Nat.succ_le_of_lt hh)).mpr fun j hj => hn j (by omega)
  rw [P.atLeast_iff,P.mul (pow_ne_zero _ T.nz) hx,T.power] at hu
  have := hu.resolve_left (mul_ne_zero (pow_ne_zero _ T.nz) hx)
  omega

theorem witness {B : MvPolynomial J ℤ} {Q : MvPolynomial (Option J) ℤ}
    {f : J → F} {g : J → k[X]} (hb : Clears B d Q)
    (h : ∀ j, T.Trace H (T.t^a * f j) (g j))
    (hx : atVars f B ≠ 0) (ho : P.ord (atVars f B) ≤ a)
    (hh : a*d+a < H) :
    ∃ n ≤ a*d+a, (withDen (X^a) g Q).coeff n ≠ 0 := by
  have ht := Trace.cleared h Q a
  rw [hb.value (mul_inv_cancel₀ (pow_ne_zero _ T.nz)),← pow_mul] at ht
  exact seen ht hx ho hh

variable [Fintype J] {Λ : Finset (J → ℕ)}

theorem clear_row (T : P.Parameter) (c : Entries Λ → F) (x : J → F) (j : Λ) (a : ℕ) :
    row (T.t^a) (fun l => T.t^a * c l) j (fun i => T.t^a * x i) =
      T.t^(a*(Cluster.degree Λ+1)) * Cluster.value c j x := by
  let b := T.t^a
  have hb : b ≠ 0 := pow_ne_zero _ T.nz
  have he := row_normalize (mul_inv_cancel₀ hb) (fun l => b*c l) j (fun i => b*x i)
  simp only [inv_mul_cancel_left₀ hb] at he
  rw [pow_mul,← he,← mul_assoc,← mul_pow,mul_inv_cancel₀ hb,one_pow,one_mul]

theorem contact {f : J → F} {g : J → k[X]} {c : Entries Λ → F} {e : Entries Λ → k[X]}
    (hc : ∀ l, T.Trace H (T.t^a * c l) (e l)) (hx : ∀ i, T.Trace H (T.t^a * f i) (g i))
    {j : Λ} (ho : P.atLeast m (Cluster.value c j f))
    (hh : m+a*(Cluster.degree Λ+1) ≤ H) :
    ∀ n < m+a*(Cluster.degree Λ+1), (row (X^a) e j g).coeff n = 0 := by
  have ht := Trace.equation hc hx a j
  rw [T.clear_row] at ht
  refine (ht.equiv hh).mp ?_
  rw [mul_comm (T.t^_)]
  exact ho.mul (P.atLeast_iff.mpr (.inr (T.power _).ge))

end BoxMoments.Poles.Place.Parameter
