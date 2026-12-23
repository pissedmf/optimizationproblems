module

public import BoxMoments.Families.Ring
public import BoxMoments.LocalHeights.Chart

/-!
# A principal test and a rational point in every required open

Start with any fixed principal smooth chart on the one-site fibre. The
additional tuple polynomial may depend on the generic condition upstairs.
The list of parameters and the inverse chart are independent of it.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Families.Model

open Asymptotic Geometry Support LocalHeights

variable {S : Scale} {ι κ L : Type*} {r : ℕ} {V : Fibre S ι} {P : Parameters S}
  {Y : FixedPair} (M : Model V P r κ)

instance : CharZero M.R :=
  charZero_of_injective_ringHom (M.A.q.comp C).injective

theorem test (a : M.R) (ha : a ≠ 0) :
    ∃ p : MvPolynomial (Blocks r ι κ) S.source, survives V (MvPolynomial.map S.reduce p) ∧
    ∀ (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) (f : M.R →+* ℚ),
      M.A.Represents f (P.coordinates i x c) → atTuple (specialize p i) x c ≠ 0 → f a ≠ 0 := by
  obtain ⟨d,hd,q,hq⟩ := M.A.lift a
  have he : M.A.poly q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero ha (Nat.cast_ne_zero.mpr hd.ne')
  refine ⟨_,(M.lives q).mp he,fun i x c f hf ht hz => ht ?_⟩
  rw [specialize_integral,← Int.cast_eq_zero (α := ℚ),← M.A.evaluates hf,hq,_root_.map_mul,
    hz,zero_mul]

variable [Finite ι] [Fintype κ]

structure Lifts (M : Model V P r κ) (B : Birational.Chart Y M.R) (T : Tests ι κ L)
    (w : MvPolynomial ι S.source) (O : Y.datum.Point → Prop) where
  Q : LocalHeights.Chart V r T
  fixed : Q.W.chart = w
  u : Site Q → B.Point
  coordinates : ∀ z, M.A.Represents (u z).val (P.coordinates z.i z.x z.c)
  inside : ∀ z, O (B.point (u z))

theorem lift (B : Birational.Chart Y M.R) (T : Tests ι κ L)
    {w : MvPolynomial ι S.source} (hw : MvPolynomial.map S.reduce w ∉ V.ideal)
    {O : Y.datum.Point → Prop} (hO : ∀ᶠ y in Y.datum.generic, O y) :
    Nonempty (Lifts M B T w O) := by
  obtain ⟨a,ha,hu⟩ := B.generic hO
  obtain ⟨p,hp,he⟩ := M.test a ha
  let W : Opens V (Fin r) κ := ⟨w,p,hw,hp⟩
  let Q : LocalHeights.Chart V r T := ⟨W,_,specialize_all V P (κ := κ) r⟩
  have hs (z : Site Q) : ∃ g : B.Point,
      M.A.Represents g.val (P.coordinates z.i z.x z.c) ∧ O (B.point g) := by
    have h : relations V P r κ ≤ RingHom.ker (integerPoint P z.i z.x z.c) :=
      z.good z.x z.c z.admissible.onFibre
    obtain ⟨f,hf⟩ := M.exists_map (z := P.coordinates z.i z.x z.c) h
    obtain ⟨h₀,h₁⟩ := hu f (he z.i z.x z.c f hf z.admissible.openSet)
    exact ⟨⟨f,h₀⟩,hf,h₁⟩
  choose u hcoord hin using hs
  exact ⟨Q,rfl,u,hcoord,hin⟩

end BoxMoments.Families.Model
