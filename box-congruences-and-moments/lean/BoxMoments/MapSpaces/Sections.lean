module

public import BoxMoments.MapSpaces.Divisors
public import BoxMoments.Parameters.Order

/-!
# Sections of an effective divisor on the source

The pole condition is a vector space condition. A nonzero section cannot
vanish to positive order at more than deg D distinct points. The same argument applies to
the difference of two maps with different pole divisors.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces

open Poles Curve

variable {k F α : Type*} [Field k] [Field F] [Algebra k F]
    (C : Curve k F α) (D : α →₀ ℕ)

theorem bound_iff (x : F) : C.bounded D x ↔ ∀ p, ↑(-(D p:ℤ)) ≤ (C.place p).v x := by
  unfold bounded
  by_cases h : x = 0
  · simp [h,Place.ord]
  simp only [← Place.coe _ h,WithTop.coe_le_coe]

def sections : Submodule k F where
  carrier := {x | C.bounded D x}
  zero_mem' := (bound_iff C D 0).mpr (fun p => by rw [(C.place p).v.map_zero]; exact le_top)
  add_mem' := fun {x y} hx hy => (bound_iff C D _).mpr fun p =>
    (C.place p).v.map_le_add ((bound_iff C D x).mp hx p) ((bound_iff C D y).mp hy p)
  smul_mem' := by
    intro a x hx
    apply (bound_iff C D _).mpr
    intro p
    by_cases ha : a = 0
    · rw [ha,zero_smul,(C.place p).v.map_zero]; exact le_top
    rw [Algebra.smul_def,(C.place p).v.map_mul,(C.place p).trivial _ ha,zero_add]
    exact (bound_iff C D _).mp hx p

theorem regular {p : α} (hp : D p = 0) {x : F} (hx : C.bounded D x) :
    (C.place p).atLeast 0 x :=
  (C.place p).atLeast_iff.mpr (.inr (by simpa [hp] using hx p))

variable {C D} {E : α →₀ ℕ} {x y : F}

theorem larger (h : D ≤ E) (hx : C.bounded D x) : C.bounded E x :=
  fun p => (neg_le_neg (Int.ofNat_le.mpr (h p))).trans (hx p)

theorem difference (hx : C.bounded D x) (hy : C.bounded E y) :
    C.bounded (D+E) (x-y) :=
  (sections C (D+E)).sub_mem (larger (fun _ => Nat.le_add_right _ _) hx)
    (larger (fun _ => Nat.le_add_left _ _) hy)

theorem detects {n : ℕ} (q : Fin n ↪ α) (hn : degree D < n) (hx : C.bounded D x)
    (h : ∀ i, (C.place (q i)).atLeast 1 x) : x = 0 := by
  by_contra he
  have ht (i) : 1 ≤ C.charge D x (q i) := by
    have hp := ((C.place (q i)).atLeast_iff.mp (h i)).resolve_left he
    unfold charge
    omega
  have hc := (sum_le_sum (s := univ) (fun i _ => ht i)).trans (Curve.contacts hx he q)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hc
  exact hn.not_ge hc

theorem equal_maps {d : ℕ} (q : Fin (2*d+1) ↪ α)
    (hx : C.bounded D x) (hy : C.bounded E y)
    (hD : degree D = d) (hE : degree E = d)
    (h : ∀ i, (C.place (q i)).atLeast 1 (x-y)) : x = y := by
  apply sub_eq_zero.mp (detects q _ (difference hx hy) h)
  have he : degree (D+E) = degree D + degree E := map_add deg D E
  omega

end BoxMoments.MapSpaces
