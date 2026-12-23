module

public import BoxMoments.Families.Finite

/-!
# Rational points on the total space

Every coordinate in the ground field is a germ of rational numbers.
Use one simultaneous specialization for generators of the ideal and
the single inequation defining the desired principal open.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Families

open Asymptotic Geometry LocalHeights

variable {σ : Type*} {S : Scale}

def RationallyDense (I : Ideal (MvPolynomial σ ℚ)) :=
  ∀ p ∉ I, ∃ x : σ → ℚ, I ≤ RingHom.ker (eval x) ∧ eval x p ≠ 0

theorem germ_realization (x : σ → S.ground) :
    ∃ z : ℕ → σ → ℚ, ∀ p : MvPolynomial σ ℚ,
      eval₂Hom (algebraMap ℚ S.ground) x p = 0 ↔ ∀ᶠ i in U, eval (z i) p = 0 := by
  choose t ht _ using fun i => Scale.rational (x i)
  let z (n : ℕ) (i : σ) := t i n
  let a := algebraMap ℚ Geo
  let j := algebraMap S.ground Ambient
  have hx : j ∘ x = germ a z := funext fun i => (ht i).symm
  have hc : ∀ c : ℚ, (j.comp (algebraMap ℚ S.ground)) c =
      takeLimit (fun _ => a ((RingHom.id ℚ) c)) := by
    let k : ℚ →+* Ambient := takeLimit.comp (Pi.constRingHom ℕ Geo |>.comp a)
    exact fun c => DFunLike.congr_fun (Subsingleton.elim _ k) c
  refine ⟨z,fun p => ?_⟩
  rw [← (map_eq_zero_iff j j.injective),map_eval₂Hom]
  change eval₂Hom _ (j ∘ x) p = 0 ↔ _
  rw [hx,evaluate_germ a z _ _ hc,limit_zero]
  exact Filter.eventually_congr (Eventually.of_forall fun i => map_eq_zero_iff a a.injective)

theorem rational_dense [Finite σ] (I : Ideal (MvPolynomial σ ℚ))
    (h : ∀ p ∉ I, ∃ x : σ → S.ground,
      I ≤ RingHom.ker (eval₂Hom (algebraMap ℚ S.ground) x) ∧
      eval₂Hom (algebraMap ℚ S.ground) x p ≠ 0) : RationallyDense I := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := h p hp
  obtain ⟨z,hz⟩ := germ_realization x
  have he : ∀ᶠ i in U, I ≤ RingHom.ker (eval (z i)) := by
    let f i (_ : Unit) := eval (z i)
    have hh : ∀ q ∈ I, ∀ᶠ i in U, ∀ u, True → f i u q = 0 := by
      intro q hq
      filter_upwards [(hz q).mp (RingHom.mem_ker.mp (hx hq))] with i hi _ _
      exact hi
    filter_upwards [finite_test I (fun _ _ => True) f hh] with i hi
    exact hi () trivial
  by_contra! hn
  exact hp ((hz p).mpr (he.mono (fun i hi => hn (z i) hi)))

theorem dense {ι : Type*} [Finite ι] (V : Fibre S ι) (P : Parameters S)
    (r : ℕ) (κ : Type*) [Finite κ] : RationallyDense (relations V P r κ) := by
  apply rational_dense (S := S)
  intro p hp
  rw [mem,not_forall] at hp
  obtain ⟨z,hz⟩ := hp
  exact ⟨tuple P z.x z.c,fun _ h => RingHom.mem_ker.mpr ((mem V P).mp h z),hz⟩

end BoxMoments.Families
