module

public import BoxMoments.Families.Extension
public import BoxMoments.Asymptotic.Coordinates

/-!
# Reading a finite polynomial at a sequence of points

The input coordinates may have arbitrary size. The coefficients specialize
to integers, or they can be fixed rational numbers. Only finite operations
occur in comparing the polynomial with the germ of its evaluations.
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter

namespace BoxMoments.Families

open Geometry Asymptotic Support

variable {R A σ ι : Type*} [CommRing R] [CommRing A] {S : Scale}

def germ (j : A →+* Geo) (z : ℕ → σ → A) (k : σ) := takeLimit (fun i => j (z i k))

theorem evaluate_germ (j : A →+* Geo) (z : ℕ → σ → A)
    (a : R →+* Ambient) (b : ℕ → R →+* A)
    (ha : ∀ c, a c = takeLimit (fun i => j (b i c))) (p : MvPolynomial σ R) :
    eval₂Hom a (germ j z) p = takeLimit (fun i => j (eval₂Hom (b i) (z i) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using ha c
  | add p q hp hq =>
    simp only [_root_.map_add,hp,hq]
    exact (_root_.map_add takeLimit _ _).symm
  | mul_X p i hp =>
    simp only [_root_.map_mul,eval₂Hom_X',hp,germ]
    exact (_root_.map_mul takeLimit _ _).symm

theorem integral_germ (z : ℕ → σ → ℤ) (p : MvPolynomial σ S.source) :
    eval₂Hom (algebraMap S.ground Ambient) (germ (Int.castRingHom Geo) z)
      (map S.reduce p) = 0 ↔ ∀ᶠ i in U, eval (z i) (specialize p i) = 0 := by
  let j := Int.castRingHom Geo
  have he := evaluate_germ j z S.value S.read (fun _ => rfl) p
  rw [coe_eval₂Hom,eval₂_map]
  change eval₂Hom S.value (germ j z) p = 0 ↔ _
  rw [he,limit_zero]
  apply Filter.eventually_congr
  filter_upwards with i
  rw [specialize,eval_map]
  exact Int.cast_eq_zero

theorem solution_germ {V : Fibre S ι} (z : ℕ → ι → ℤ)
    (hz : ∀ᶠ i in U, V.contains i (z i)) : solution V (germ (Int.castRingHom Geo) z) := by
  let e := eval₂Hom (algebraMap S.ground Ambient) (germ (Int.castRingHom Geo) z)
  have he : V.ideal ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact RingHom.mem_ker.mpr ((integral_germ z p).mpr (hz.mono (fun _ h => h _ hp)))
  exact fun _ hp => RingHom.mem_ker.mp (he hp)

end BoxMoments.Families
