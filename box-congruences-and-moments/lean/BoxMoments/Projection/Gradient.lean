module

public import BoxMoments.Projection.Plane

/-!
# A nonzero derivative at every surviving prime

The two projected derivatives together with the derivative along the
period recover the first linear coefficient by the inverse matrix.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction Patch MvPolynomial

namespace Basis

variable {v : Triple} (D : Basis v) (s : Slot) {m n p : ℕ} (e : Edge m)

def slope (s : Slot) (e : Edge m) (x : Triple) := e.A*s.i x + e.B*s.j x

theorem recover :
    ∃ a b c : ℤ, slope s e D.left * a + slope s e D.right * b + slope s e v * c = e.A := by
  obtain ⟨x,hi,hj⟩ := s.axis
  have h := D.inverse x s.i s.hi
  have k := D.inverse x s.j s.hj
  rw [hi] at h
  rw [hj] at k
  refine ⟨(D.project x).1,(D.project x).2,dot D.t x,?_⟩
  unfold slope
  linear_combination e.A*h + e.B*k

theorem survives (hp : p.Prime) (hd : p ∣ n) (hn : n ∣ m)
    (h : (Local.law e).Period n (s.i v) (s.j v)) :
    (slope s e D.left:ZMod p) ≠ 0 ∨ (slope s e D.right:ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : (p:ℤ) ∣ slope s e v :=
    (Int.ofNat_dvd.mpr hd).trans (Law.period_iff.mp h).2.2
  by_contra! hh
  have hl := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.1
  have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.2
  obtain ⟨a,b,c,he⟩ := D.recover s e
  apply (e.regular p hp (hd.trans hn)).1.ne_zero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_left hr _))
    (dvd_mul_of_dvd_left hc _)

theorem regular (hp : p.Prime) (hd : p ∣ n) (hn : n ∣ m)
    (h : (Local.law e).Period n (s.i v) (s.j v)) (z : ℤ × ℤ) :
    RegularAt p (D.equation s e) z := by
  have hc := (e.regular p hp (hd.trans hn)).2.2
  rcases D.survives s e hp hd hn h with hl | hr
  · refine ⟨0,?_⟩
    simp only [equation,form,Edge.value,Edge.form_cast,Derivation.leibniz,smul_eq_mul,
      map_add,map_mul,pderiv_C,pderiv_X,substitute_C,substitute_first,substitute_second,
      map_zero,hc]
    simpa [slope] using hl
  refine ⟨1,?_⟩
  simp only [equation,form,Edge.value,Edge.form_cast,Derivation.leibniz,smul_eq_mul,
    map_add,map_mul,pderiv_C,pderiv_X,substitute_C,substitute_first,substitute_second,
    map_zero,hc]
  simpa [slope] using hr

theorem test {E : Points} (hd : n ∣ m) (h : (Local.law e).Period n (s.i v) (s.j v))
    (he : ∀ x ∈ E, e.Solves (s.i x) (s.j x)) :
    Good n 3 (E.image D.project) (D.equation s e) := by
  refine ⟨(D.degree s e).trans (by decide),?_,fun _ hp hu z _ => D.regular s e hp hu hd h z⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact D.onPlane s e hd h (he x hx)

end Basis

end BoxMoments.Projection
