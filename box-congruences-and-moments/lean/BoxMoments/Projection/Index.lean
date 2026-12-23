module

public import BoxMoments.Projection.Size

/-!
# The exact local index of the group of polynomial translations

A first coordinate modulo the compulsory divisor and the full linear
residue classify the cosets. The second linear coefficient is a unit.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction

theorem divides {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    (rest m a:ℤ) ∣ b ↔ (m:ℤ) ∣ a*b := by
  rw [Int.natCast_dvd,rest_iff hm,Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,
    Int.natAbs_mul,Int.natAbs_natCast]

namespace Local

variable {m : ℕ} (e : Edge m)

def law : Law := ⟨e.A,e.B,e.C⟩

theorem unit : IsUnit (e.B:ZMod m) := by
  have hc : IsCoprime e.B (m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp hd hn
    let : Fact p.Prime := ⟨hp⟩
    exact (e.regular p hp hn).2.1.ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd))
  obtain ⟨a,b,h⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod m) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    add_zero,Int.cast_one] at h'
  exact isUnit_of_mul_isUnit_right (h' ▸ isUnit_one)

def key (x y : ℤ) : ZMod (rest m e.C) × ZMod m :=
  (x,((e.A*x+e.B*y:ℤ):ZMod m))

theorem onto : Function.Surjective (fun z : ℤ × ℤ => key e z.1 z.2) := by
  rintro ⟨u,v⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective ((↑(unit e).unit⁻¹:ZMod m)*(v-(e.A:ZMod m)*(a:ZMod m)))
  refine ⟨(a,b),Prod.ext rfl ?_⟩
  simp only [key,Int.cast_add,Int.cast_mul,hb,← mul_assoc,(unit e).mul_val_inv,one_mul]
  ring

theorem classify (hm : 0 < m) (x y u v : ℤ) :
    key e x y = key e u v ↔ (law e).Period m (x-u) (y-v) := by
  have sub (s t : ℤ) (n : ℕ) : (s:ZMod n) = t ↔ (n:ℤ) ∣ s-t := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [key,Prod.mk.injEq,sub,divides hm,Law.period_iff,law]
  rw [show e.A*x+e.B*y-(e.A*u+e.B*v) = e.A*(x-u)+e.B*(y-v) by ring]
  refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hh : (m:ℤ) ∣ e.B*(e.C*(y-v)) := by
    convert! dvd_sub (dvd_mul_of_dvd_right h.2 e.C) (dvd_mul_of_dvd_right h.1 e.A)
      using 1
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul] at hh
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (unit e).mul_left_cancel (by rw [hh,mul_zero])

theorem compulsory {k : ℕ} (hm : 0 < m) (hd : (m:ℤ) ∣ e.C*k) :
    rest m e.C ∣ k := (rest_iff hm).mpr hd

end Local

end BoxMoments.Projection
