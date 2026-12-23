module

public import BoxMoments.Local.Sites

/-!
# Stripping the common gcds from the leading coefficients
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {p q i : ℕ} {x y : ℤ} {e : Entry} {k : Key}

theorem Regular.of_mul (h : Regular p (x*y)) : Regular p x ∧ Regular p y :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd _),fun hd => h (dvd_mul_of_dvd_right hd _)⟩

theorem split_factor (hp : p.Prime) (he : Exact p i x) (hd : y ∣ x) (hs : (p : ℤ)^i ∣ y) :
    strip p i x = strip p i y * (x/y) ∧ Regular p (x/y) ∧ Regular p (strip p i y)
    := by
  have hh : strip p i x = strip p i y * (x/y) := by
    apply mul_left_cancel₀ (pow_ne_zero i (Int.natCast_ne_zero.mpr hp.ne_zero))
    rw [he.restore,← mul_assoc,strip,Int.mul_ediv_cancel' hs,Int.mul_ediv_cancel' hd]
  have hu := he.unit
  rw [hh] at hu
  exact ⟨hh,hu.of_mul.2,hu.of_mul.1⟩

structure Scaled (p : ℕ) (k : Key) (e : Entry) : Prop where
  x : Exact p (ord p k.X) e.u
  y : Exact p (ord p k.Y) e.v
  first : strip p (ord p k.X) e.u = strip p (ord p k.X) k.X * (e.pair k).1
  second : strip p (ord p k.Y) e.v = strip p (ord p k.Y) k.Y * (e.pair k).2
  unitX : Regular p (e.pair k).1
  unitY : Regular p (e.pair k).2
  stripX : Regular p (strip p (ord p k.X) k.X)
  stripY : Regular p (strip p (ord p k.Y) k.Y)

theorem scaling (hp : p.Prime) (hq : 0 < q) (he : e.key q = k)
    (hx : ord p k.X < ord p q) (hy : ord p k.Y < ord p q) : Scaled p k e := by
  subst k
  have hu := exact_part (x := e.u) hp hq hx
  have hv := exact_part (x := e.v) hp hq hy
  obtain ⟨h₁,h₂,h₃⟩ := split_factor hp hu (Int.natCast_dvd.mpr (part_dvd_abs _ _))
    (ord_dvd _ _)
  obtain ⟨h₄,h₅,h₆⟩ := split_factor hp hv (Int.natCast_dvd.mpr (part_dvd_abs _ _))
    (ord_dvd _ _)
  exact ⟨hu,hv,h₁,h₄,h₂,h₅,h₃,h₆⟩

end BoxMoments.Pairing.Local
