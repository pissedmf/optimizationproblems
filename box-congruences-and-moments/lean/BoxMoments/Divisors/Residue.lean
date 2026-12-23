module

public import BoxMoments.Divisors.Orders

/-!
# The residue of a ratio with logarithmically small derivative

At a divisor with strict gain the ratio is a unit. Its residue is
algebraic, and every integral polynomial killing that residue vanishes
to the full order of the gain.
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing

namespace BoxMoments.Divisors

attribute [local instance 2000] Ring.toIntAlgebra

def Tiny {R : Type*} [CommRing R] (π x h t : R) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ D : Derivation ℤ (Jet π N) (Jet π N),
    cut π N π ∣ D (cut π N π) → cut π N (t*x) ∣ cut π N h * D (cut π N x)

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {x π t h : R}

theorem cancel_cut (hπ : Irreducible π) (hh : h ≠ 0) (ht : t ≠ 0) (hs : ¬ t ∣ h*x) :
    ∃ N : ℕ, 0 < N ∧ x*π ∣ π^N ∧
      ∀ z : Jet π N, cut π N t ∣ cut π N h * z → cut π N (x*π) ∣ z := by
  obtain ⟨N,hn,hd⟩ := in_power hπ ht
  have hm : h * (x*π) ∣ t := (mul_assoc h x π) ▸ strict_dvd hπ hs
  refine ⟨N,hn,((dvd_mul_left _ _).trans hm).trans hd,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := cut_surj π N z
  rw [← map_mul,cut_dvd hd] at hz
  exact map_dvd _ ((mul_dvd_mul_iff_left hh).mp (hm.trans hz))

variable [Algebra ℚ R]

theorem detect_zero (hπ : Irreducible π) (hh : h ≠ 0) (ht : t ≠ 0) (hz : π ∣ x)
    (hc : ∀ N : ℕ, 0 < N → ∀ D : Derivation ℤ (Jet π N) (Jet π N),
      cut π N π ∣ D (cut π N π) → cut π N t ∣ cut π N h * D (cut π N x)) :
    t ∣ h*x := by
  by_contra hs
  have hx : x ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨N,hn,hd,he⟩ := cancel_cut hπ hh ht hs
  obtain ⟨D,hd',hr⟩ := normal_direction hπ hn
  exact euler_leading hπ hn hd' hr hx hz hd
    (he _ (hc N hn D (dvd_of_eq hd'.symm)))

theorem Tiny.unit (hπ : Irreducible π) (hh : h ≠ 0) (ht : t ≠ 0)
    (hs : ¬ t ∣ h) (hx : x ≠ 0) (hc : Tiny π x h t) : IsUnit x := by
  by_contra hn
  have hz := (residue_zero hπ).mp (not_not.mp ((residue_ne_zero_iff_isUnit _).not.mpr hn))
  have he := detect_zero (t := t*x) hπ hh (mul_ne_zero ht hx) hz hc
  exact hs ((mul_dvd_mul_iff_right hx).mp he)

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℚ R] in
theorem Tiny.forget (hc : Tiny π x h t) {N : ℕ} (hn : 0 < N)
    (D : Derivation ℤ (Jet π N) (Jet π N)) (hd : cut π N π ∣ D (cut π N π)) :
    cut π N t ∣ cut π N h * D (cut π N x) :=
  (_root_.map_dvd (cut π N) (dvd_mul_right t x)).trans (hc _ hn D hd)

theorem Tiny.algebraic (hπ : Irreducible π) (hh : h ≠ 0) (ht : t ≠ 0)
    (hs : ¬ t ∣ h) (hc : Tiny π x h t) : IsAlgebraic ℚ (residue R x) := by
  by_contra ha
  obtain ⟨δ,he⟩ := tangent_direction (x := residue R x) ha
  obtain ⟨N,hn,_,hcancel⟩ := cancel_cut (x := 1) hπ hh ht (by simpa)
  obtain ⟨D,hd,hr⟩ := tangent_jet hπ hn δ
  obtain ⟨z,hz⟩ := hcancel _ (hc.forget hn D (by rw [hd]; exact dvd_zero _))
  have hh := congrArg (reduction hπ hn) hz
  rw [hr,reduction_cut,he,map_mul,one_mul,reduction_cut,(residue_zero hπ).mpr (dvd_refl π),
    zero_mul] at hh
  exact one_ne_zero hh

theorem int_derivative {S : Type*} [CommRing S] (D : Derivation ℤ S S) (P : ℤ[X]) (y : S) :
    D y ∣ D ((P.map (Int.castRingHom S)).eval y) := by
  induction P using Polynomial.induction_on with
  | C z => simp
  | add P Q hp hq =>
    rw [Polynomial.map_add,eval_add,map_add]
    exact dvd_add hp hq
  | monomial n z ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,eval_mul,map_X,eval_X,
      D.leibniz,smul_eq_mul,smul_eq_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right ih _)

theorem int_eval_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (P : ℤ[X]) (x : S) : f ((P.map (Int.castRingHom S)).eval x) =
        (P.map (Int.castRingHom T)).eval (f x) := by
  rw [← eval_map_apply,map_map,RingHom.ext_int (f.comp (Int.castRingHom S)) (Int.castRingHom T)]

theorem Tiny.vanish (hπ : Irreducible π) (hh : h ≠ 0) (ht : t ≠ 0)
    (hc : Tiny π x h t) (P : ℤ[X])
    (hp : (P.map (Int.castRingHom (ResidueField R))).eval (residue R x) = 0) :
    t ∣ h * (P.map (Int.castRingHom R)).eval x := by
  refine detect_zero hπ hh ht ((residue_zero hπ).mp ((int_eval_map (residue R) P x).trans hp)) ?_
  intro N hn D hd
  rw [int_eval_map]
  exact (hc.forget hn D hd).trans (mul_dvd_mul_left _ (int_derivative D P _))

end BoxMoments.Divisors
