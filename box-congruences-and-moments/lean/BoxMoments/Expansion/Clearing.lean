module

public import BoxMoments.Expansion.Equation

/-!
# Clearing an arbitrary integral witness

The clearing rule is independent of the coefficient field. The
degree is an upper bound and can exceed the total degree. No
uniform bound on the number of Taylor coefficients is needed.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Expansion

variable {J R S : Type*} [CommRing R] [CommRing S]

def atVars (x : J → R) : MvPolynomial J ℤ →+* R := eval₂Hom (Int.castRingHom R) x

def withDen (z : R) (x : J → R) : MvPolynomial (Option J) ℤ →+* R :=
  atVars (fun i => i.elim z x)

theorem map_atVars (f : R →+* S) (x : J → R) (B : MvPolynomial J ℤ) :
    f (atVars x B) = atVars (f ∘ x) B := by
  rw [atVars,map_eval₂Hom,show f.comp (Int.castRingHom R) = Int.castRingHom S
    from Subsingleton.elim _ _]
  rfl

theorem map_withDen (f : R →+* S) (z : R) (x : J → R) (Q : MvPolynomial (Option J) ℤ) :
    f (withDen z x Q) = withDen (f z) (f ∘ x) Q := by
  rw [withDen,map_atVars]
  congr 2
  funext i
  cases i <;> rfl

inductive Clears : MvPolynomial J ℤ → ℕ → MvPolynomial (Option J) ℤ → Prop
  | const (a : ℤ) : Clears (C a) 0 (C a)
  | plus {f g d e B G} (hf : Clears f d B) (hg : Clears g e G) :
      Clears (f+g) (d+e) (B * X none ^ e + G * X none ^ d)
  | times {f d B} (hf : Clears f d B) (i : J) : Clears (f * X i) (d+1) (B * X (some i))

theorem clear_exists (B : MvPolynomial J ℤ) :
    ∃ d Q, Clears B d Q := by
  induction B using MvPolynomial.induction_on with
  | C a => exact ⟨_,_,.const a⟩
  | add _ _ hf hg =>
    obtain ⟨_,_,hf⟩ := hf
    obtain ⟨_,_,hg⟩ := hg
    exact ⟨_,_,.plus hf hg⟩
  | mul_X _ i hf =>
    obtain ⟨_,_,hf⟩ := hf
    exact ⟨_,_,.times hf i⟩

theorem withDen_none (z : R) (x : J → R) : withDen z x (X none) = z :=
  eval₂Hom_X' _ _ _

theorem withDen_some (z : R) (x : J → R) (i : J) : withDen z x (X (some i)) = x i :=
  eval₂Hom_X' _ _ _

theorem Clears.apply {B : MvPolynomial J ℤ} {d : ℕ} {Q : MvPolynomial (Option J) ℤ}
    (h : Clears B d Q) {z s : R} (hz : z*s = 1) (x : J → R) :
    s^d * withDen z x Q = atVars (fun i => s*x i) B := by
  induction h with
  | const a => rw [pow_zero,one_mul,withDen,atVars,atVars,eval₂Hom_C,eval₂Hom_C]
  | @plus f g d e B G _ _ ih ij =>
    rw [map_add,map_add,← ih,← ij,map_mul,map_mul,map_pow,map_pow,withDen_none,pow_add]
    have hd : z^d * s^d = 1 := by rw [← mul_pow,hz,one_pow]
    have he : z^e * s^e = 1 := by rw [← mul_pow,hz,one_pow]
    calc
      _ = s^d * withDen z x B * (z^e * s^e) + s^e * withDen z x G * (z^d * s^d) := by ring
      _ = _ := by rw [hd,he,mul_one,mul_one]
  | times _ i ih =>
    rw [map_mul,map_mul,← ih,withDen_some,pow_succ,atVars,eval₂Hom_X']
    ring

theorem Clears.value {B : MvPolynomial J ℤ} {d : ℕ} {Q : MvPolynomial (Option J) ℤ}
    (h : Clears B d Q) {z s : R} (hz : z*s = 1) (x : J → R) :
    withDen z (fun i => z*x i) Q = z^d * atVars x B := by
  rw [← one_mul (withDen _ _ _),← one_pow d,← hz,mul_pow,mul_assoc,h.apply hz]
  simp only [← mul_assoc,mul_comm s z,hz,one_mul]

end BoxMoments.Expansion
