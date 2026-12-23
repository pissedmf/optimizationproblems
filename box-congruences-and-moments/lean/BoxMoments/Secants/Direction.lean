module

public import BoxMoments.Secants.Sixth

/-!
# A divided secant and its slope congruence

The base point and its mate lie in one target fibre. Only the
depth of this particular target is used to drop the quadratic term.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q p r H K : ℕ} {a b : ℤ} {c d t : ZMod q} {x y : Pt} {E : Points}

structure Direction (p r H K : ℕ) (c d : ZMod q) (x : Pt) where
  u : ℤ
  v : ℤ
  first : u ≠ 0
  second : v ≠ 0
  shortX : step p r * u.natAbs < H
  shortY : step p r * v.natAbs < K
  line : (testMod p r:ℤ) ∣ linX c x*u + linY d x*v

def Paired (p r : ℕ) (c d : ZMod q) (E : Points) (x : Pt) :=
  ∃ y ∈ E, y ≠ x ∧ phase c d x = phase c d y ∧ Same (step p r) x y

theorem length {A s : ℕ} {b m n z : ℤ} (hm : m ∈ interval b A) (hn : n ∈ interval b A)
    (he : n-m = (s:ℤ)*z) : s * z.natAbs < A := by
  rw [mem_interval] at hm hn
  have h : (n-m).natAbs < A := by omega
  rwa [he,Int.natAbs_mul,Int.natAbs_natCast] at h

variable [NeZero q]

theorem reduced (U : Sixth p r q) (hx : At c d t x) (hy : At c d t y)
    (hl : depth t = p^2) {u v : ℤ}
    (hu : y.1-x.1 = (step p r:ℤ)*u) (hv : y.2-x.2 = (step p r:ℤ)*v) :
    (testMod p r:ℤ) ∣ linX c x*u + linY d x*v := by
  have hh := hx.secant hy
  rw [test,hu,hv] at hh
  have hq : (q:ℤ) = (step p r:ℤ)*testMod p r := by exact_mod_cast U.split
  rw [hq,show linX c x * ((step p r:ℤ) * u) + linY d x * ((step p r:ℤ) * v) +
      quad t x * ((step p r:ℤ)*u) * ((step p r:ℤ)*v) =
        (step p r:ℤ) * (linX c x*u + linY d x*v + ((quad t x * step p r)*u)*v) by ring,
    mul_dvd_mul_iff_left (by exact_mod_cast U.pos.ne' : (step p r:ℤ) ≠ 0)] at hh
  have ht := mul_dvd_mul (depth_quad x t) (dvd_refl (step p r:ℤ))
  rw [hl,← Nat.cast_mul,show p^2*step p r = testMod p r by unfold step testMod; ring] at ht
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)).mp hh

theorem direction (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hx : x ∈ E) (hm : Paired p r c d E x) : Nonempty (Direction p r H K c d x) := by
  obtain ⟨y,hy,hn,he,⟨u,hu⟩,⟨v,hv⟩⟩ := hm
  have hl : (q:ℤ) ∣ y.1-x.1 ↔ (q:ℤ) ∣ y.2-x.2 :=
    (P.at_point hx he).matching (P.at_point hy rfl) P.first P.second (dvd_refl _)
  have hw : H ≤ q ∨ K ≤ q := (U.unique_side P.area).imp
    (fun h => h.trans (Nat.le_of_dvd (NeZero.pos q) U.divides))
    (fun h => h.trans (Nat.le_of_dvd (NeZero.pos q) U.divides))
  have hn' : ¬ Same q x y := fun h => hn (P.unique hx hy he hw h).symm
  refine ⟨⟨u,v,?_,?_,length (P.box _ hx).1 (P.box _ hy).1 hu,
    length (P.box _ hx).2 (P.box _ hy).2 hv,
    reduced U (P.at_point hx he) (P.at_point hy rfl) (P.target _ hy) hu hv⟩⟩
  · intro h
    have hz : (q:ℤ) ∣ y.1-x.1 := by rw [hu,h,mul_zero]; exact dvd_zero _
    exact hn' ⟨hz,hl.mp hz⟩
  intro h
  have hz : (q:ℤ) ∣ y.2-x.2 := by rw [hv,h,mul_zero]; exact dvd_zero _
  exact hn' ⟨hl.mpr hz,hz⟩

end BoxMoments.Secants
