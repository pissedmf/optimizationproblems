module

public import BoxMoments.Projection.Index

/-!
# A single gcd class for quadratic congruences

Relative to a fixed root z, group the other roots by gcd(m,y-z).
On one class both nonconstant coefficients vanish after translating
to a member and using the gcd of all differences as the step.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Lines

open Patch Periods Projection

variable {m : ℕ} {x z a b c : ℤ} {T : Finset ℤ}

def quad (a b c : ℤ) {R : Type*} [CommRing R] (y : R) : R :=
  (a:R) + (b:R)*y + (c:R)*y*y

theorem tests (hm : 0 < m) (hz : (m:ℤ) ∣ quad a b c z)
    (ht : ∀ y ∈ T, (m:ℤ) ∣ quad a b c y) (hx : x ∈ T)
    (hh : ∀ y ∈ T, cut m (y-z) = cut m (x-z)) :
    (m:ℤ) ∣ (b+2*c*x)*step T x ∧ (m:ℤ) ∣ c*step T x*step T x := by
  let r := rest m (x-z)
  have hr := rest_pos hm (x-z)
  have hd : (cut m (x-z):ℤ) ∣ step T x := by
    apply Finset.dvd_gcd
    intro y hy
    have he := cut_int m (y-z)
    rw [hh y hy] at he
    change (cut m (x-z):ℤ) ∣ y-x
    rw [show y-x = y-z-(x-z) by ring]
    exact dvd_sub he (cut_int m _)
  have h₁ (y : ℤ) (hy : y ∈ T) : (r:ℤ) ∣ b+c*(y+z) := by
    have eq : r = rest m (y-z) := by simp only [r,rest,hh y hy]
    rw [eq,divides hm]
    convert! dvd_sub (ht y hy) hz using 1
    simp only [quad,Int.cast_id]
    ring
  have h₂ : (r:ℤ) ∣ c*step T x := by
    rw [← divides hr]
    apply Finset.dvd_gcd
    intro y hy
    change (rest r c:ℤ) ∣ y-x
    rw [divides hr]
    convert! dvd_sub (h₁ y hy) (h₁ x hx) using 1
    ring
  have h₃ : (m:ℤ) ∣ (b+c*(x+z))*step T x := by
    have he := mul_dvd_mul (h₁ x hx) hd
    rwa [← Nat.cast_mul,mul_comm r,cut_rest] at he
  have h₄ : (m:ℤ) ∣ c*step T x*(x-z) := by
    have he := mul_dvd_mul h₂ (cut_int m (x-z))
    rwa [← Nat.cast_mul,mul_comm r,cut_rest] at he
  have h₅ := mul_dvd_mul h₂ hd
  rw [← Nat.cast_mul,mul_comm r,cut_rest] at h₅
  refine ⟨?_,h₅⟩
  convert! dvd_add h₃ h₄ using 1
  ring

theorem identity (hm : 0 < m) (hz : (m:ℤ) ∣ quad a b c z)
    (ht : ∀ y ∈ T, (m:ℤ) ∣ quad a b c y) (hx : x ∈ T)
    (hh : ∀ y ∈ T, cut m (y-z) = cut m (x-z)) {R : Type*} [CommRing R] (u : R) :
    (m:R) ∣ quad a b c ((x:R)+(step T x:R)*u) := by
  have lift {d : ℤ} (h : (m:ℤ) ∣ d) : (m:R) ∣ (d:R) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := R) _ _ h
  obtain ⟨hl,hq⟩ := tests hm hz ht hx hh
  convert! dvd_add (dvd_add (lift (ht x hx)) (dvd_mul_of_dvd_left (lift hl) u))
    (dvd_mul_of_dvd_left (lift hq) (u^2)) using 1
  simp only [quad,Int.cast_id,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

end BoxMoments.Lines
