module

public import BoxMoments.Divisors.Bounded

/-!
# A single clearing factor for all coefficient functions
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Divisors

variable {α R : Type*} [CommRing R] {p : α → ℕ} {m n b c d : ℕ}
  {F G : R[X]} {x u v : R}

theorem common_bound (hp : ∀ a, (p a).Prime) (f : α → R →+* ℚ)
    (hf : ∀ z, Bounded p fun a => f a z) (U : Finset R) :
    ∃ D : ℕ, 0 < D ∧ ∀ a, ∀ z ∈ U, padicNorm (p a) (D * f a z) ≤ 1 := by
  choose w hw he using hf
  refine ⟨∏ z ∈ U, w z,prod_pos fun z _ => hw z,?_⟩
  intro a z hz
  have : Fact (p a).Prime := ⟨hp a⟩
  obtain ⟨r,hr⟩ := dvd_prod_of_mem w hz
  rw [hr,Nat.cast_mul,mul_comm (w z:ℚ),mul_assoc]
  exact norm_product (padicNorm.of_nat _) (he z a)

def Result (p : α → ℕ) (v : ℤ[X] → α → ℚ) :=
  ∃ (P : ℤ[X]) (Δ D : ℕ), P.coeff 0 ≠ 0 ∧ 0 < Δ ∧ 0 < D ∧
    Pairing.Local.Ratio.Bezout P Δ ∧ ∀ a, padicNorm (p a) (D * v P a) ≤ 1

theorem Data.specialize [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    (h : Data m n b c F G x u v) (hd : 0 < d) (hb : d*b = n) (hc : d*c = m)
    (hp : ∀ a, (p a).Prime) (f : α → R →+* ℚ)
    (hf : ∀ z, Bounded p fun a => f a z) (hx : ∀ a, f a x ≠ 0) (ht : ∀ a, f a (u*v) ≠ 0) :
    Result p (fun P a => f a (value m n F G x P) / f a (u*v)) := by
  obtain ⟨P,Δ,U,hp0,hΔ,hb,hU⟩ := h.equations hd hb hc
  obtain ⟨D,hD,he⟩ := common_bound hp f hf U
  refine ⟨P,Δ,D,hp0,hΔ,hD,hb,?_⟩
  intro a
  have : Fact (p a).Prime := ⟨hp a⟩
  obtain ⟨N,hN,A,hA,ha⟩ := hU (f a) (hx a) (ht a)
  exact bounded_root ha (ht a) hN fun i hi => he a _ (hA i hi)

def point (a : α) : (α → ℚ) →+* ℚ := Pi.evalRingHom (fun _ => ℚ) a

theorem Data.restricted {S : Subalgebra ℚ (α → ℚ)} [Algebra.FiniteType ℚ S]
    {X Y : S[X]} {r s t : S}
    (h : Data m n b c X Y r s t) (hd : 0 < d) (hb : d*b = n) (hc : d*c = m)
    (hp : ∀ a, (p a).Prime) (hf : ∀ z ∈ S, Bounded p z)
    (hx : ∀ a, r.val a ≠ 0) (ht : ∀ a, s.val a * t.val a ≠ 0) :
    Result p (fun P a => value m n (X.map S.val.toRingHom) (Y.map S.val.toRingHom)
      r.val P a / (s.val a * t.val a)) := by
  let f (a : α) := (point a).comp S.val.toRingHom
  obtain ⟨P,Δ,D,hp0,hΔ,hD,hb,hv⟩ :=
    h.specialize hd hb hc hp f (fun z => hf z z.property) hx ht
  refine ⟨P,Δ,D,hp0,hΔ,hD,hb,fun a => ?_⟩
  have he : f a (value m n X Y r P) =
      value m n (X.map S.val.toRingHom) (Y.map S.val.toRingHom) r.val P a :=
    congrFun (value_map S.val.toRingHom m n X Y r P) a
  dsimp only
  rw [← he]
  exact hv a

end BoxMoments.Divisors
