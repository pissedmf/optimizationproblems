module

public import BoxMoments.Divisors.Directions

/-!
# Detecting a change in order by logarithmic differentiation
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing

namespace BoxMoments.Divisors

attribute [local instance 2000] Ring.toIntAlgebra

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {x π t h : R} {N : ℕ}

theorem comparable (x y : R) : x ∣ y ∨ y ∣ x := by
  simp only [← addVal_le_iff_dvd]
  exact le_total _ _

theorem strict_dvd (hπ : Irreducible π) (h : ¬t ∣ x) : x * π ∣ t := by
  obtain ⟨y,hy⟩ := (comparable t x).resolve_left h
  have hn : ¬IsUnit y := by
    intro hu
    apply h
    rw [hy]
    simpa only [mul_one] using (mul_dvd_mul_left x (show y ∣ 1 from hu.dvd))
  have hd := (residue_zero hπ).mp (not_not.mp ((residue_ne_zero_iff_isUnit _).not.mpr hn))
  rw [hy]
  exact mul_dvd_mul_left _ hd

theorem in_power (hπ : Irreducible π) (hx : x ≠ 0) : ∃ N : ℕ, 0 < N ∧ x ∣ π^N := by
  obtain ⟨n,u,he⟩ := eq_unit_mul_pow_irreducible hx hπ
  exact ⟨n+1,Nat.succ_pos _,by
    rw [he,mul_comm,pow_succ]; exact mul_dvd_mul_left _ u.isUnit.dvd⟩

theorem deriv_divisible (hπ : Irreducible π)
    {D : Derivation ℤ (Jet π N) (Jet π N)} (hd : cut π N π ∣ D (cut π N π)) (z : R) :
    cut π N z ∣ D (cut π N z) := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hz hπ
  rw [map_mul,map_pow,D.leibniz,smul_eq_mul,smul_eq_mul]
  refine dvd_add (mul_dvd_mul_left _ (keep_power hd _)) ?_
  rw [mul_comm (cut π N (u:R))]
  exact mul_dvd_mul_left _ (u.isUnit.map _).dvd

variable [Algebra ℚ R]

theorem char_zero (S : Type*) [CommRing S] [Nontrivial S] [Algebra ℚ S] : CharZero S :=
  ⟨fun _ _ he => Nat.cast_injective (R := ℚ) ((algebraMap ℚ S).injective (by simpa using he))⟩

theorem euler_leading (hπ : Irreducible π) (hn : 0 < N)
    {D : Derivation ℤ (Jet π N) (Jet π N)}
    (hd : D (cut π N π) = cut π N π) (hr : ∀ z, reduction hπ hn (D z) = 0)
    (hx : x ≠ 0) (hs : π ∣ x) (ht : x*π ∣ π^N) :
    ¬cut π N (x*π) ∣ D (cut π N x) := by
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  have hpos : n ≠ 0 := by
    rintro rfl
    rw [pow_zero,mul_one] at hs
    exact hπ.not_isUnit (isUnit_of_dvd_unit hs u.isUnit)
  have he : D (cut π N π ^ n) = (n : Jet π N) * cut π N π ^ n := by
    rw [D.leibniz_pow,smul_eq_mul,hd,← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos),
      nsmul_eq_mul]
  let z := (n:Jet π N) * cut π N (u:R) + D (cut π N (u:R))
  have hu : reduction hπ hn z ≠ 0 := by
    have : CharZero (ResidueField R) := char_zero _
    simp only [z,map_add,map_mul,map_natCast,reduction_cut,hr,add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos) ((residue_ne_zero_iff_isUnit _).mpr u.isUnit)
  have hd' : D (cut π N ((u:R)*π^n)) = cut π N (π^n) * z := by
    rw [map_mul,map_pow,D.leibniz,smul_eq_mul,smul_eq_mul,he]
    dsimp [z]
    ring
  rw [hd']
  intro hdvd
  apply hu
  obtain ⟨w,hw⟩ := cut_surj π N z
  rw [← hw,← map_mul,cut_dvd ht] at hdvd
  have hh : π^n*π ∣ π^n*w :=
    (show π^n*π ∣ (u:R)*π^n*π by rw [mul_assoc]; exact dvd_mul_left _ _).trans hdvd
  rw [← hw,reduction_cut,residue_zero hπ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp hh

end BoxMoments.Divisors
