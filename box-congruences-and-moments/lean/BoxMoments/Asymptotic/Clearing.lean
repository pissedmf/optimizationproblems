module

public import BoxMoments.Asymptotic.Field
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Clearing denominators over sequences

A polynomial over the coefficient field can be cleared before passing
to any particular modulus. Iterating the construction also clears
polynomial relations in two variables.
-/

@[expose] public section

noncomputable section

open Filter Polynomial

namespace BoxMoments.Asymptotic

def liftInt : (ℕ → ℤ) →+* Ambient :=
  takeLimit.comp (RingHom.pi fun i => (Int.castRingHom Geo).comp (Pi.evalRingHom _ i))

theorem liftInt_def (f : ℕ → ℤ) : liftInt f = takeLimit (fun i => (f i : Geo)) := rfl

theorem liftInt_ne {f : ℕ → ℤ} : liftInt f ≠ 0 ↔ ∀ᶠ i in U, f i ≠ 0 := by
  rw [liftInt_def,limit_ne]
  simp

namespace Scale

variable (S : Scale)

def source : Subring (ℕ → ℤ) where
  carrier := {f | S.Small (liftInt f)}
  zero_mem' := by change S.Small _; rw [map_zero]; exact .zero
  one_mem' := by change S.Small _; rw [map_one]; exact .one
  neg_mem' := by
    intro a ha
    change S.Small (liftInt (-a))
    rw [map_neg]
    exact Small.neg ha
  add_mem' := by
    intro a b ha hb
    change S.Small (liftInt (a+b))
    rw [_root_.map_add]
    exact Small.add ha hb
  mul_mem' := by
    intro a b ha hb
    change S.Small (liftInt (a*b))
    rw [_root_.map_mul]
    exact Small.mul ha hb

def value : S.source →+* Ambient := liftInt.comp S.source.subtype

def read (i : ℕ) : S.source →+* ℤ := (Pi.evalRingHom _ i).comp S.source.subtype

variable {S}

theorem bounds (f : S.source) : ∃ a : ℕ, ∀ᶠ i in U, (S.read i f).natAbs ≤ S.N i^a := by
  obtain ⟨g,he,a,ha⟩ := (show S.Small (liftInt f) from f.property)
  refine ⟨a,?_⟩
  filter_upwards [ha,limit_eq.mp he] with i hi h
  have hh : g i = S.read i f := Int.cast_injective (α := Geo) h
  exact hh ▸ hi

theorem read_ne {d : S.source} : S.value d ≠ 0 ↔ ∀ᶠ i in U, S.read i d ≠ 0 :=
  liftInt_ne (f := d.val)

theorem Small.lift {x : Ambient} (hx : S.Small x) : ∃ f : S.source, S.value f = x := by
  obtain ⟨f,h,ha⟩ := hx
  exact ⟨⟨f,show S.Small (liftInt f) from by rw [liftInt_def,h]; exact ⟨f,h,ha⟩⟩,h⟩

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

def Clears (j : S.source →+* A) (φ : A →+* B) (ψ : D →+* B) :=
  ∀ z : D, ∃ d : S.source, S.value d ≠ 0 ∧ ∃ a : A, φ a = φ (j d) * ψ z

theorem Clears.polynomial {j : S.source →+* A} {φ : A →+* B} {ψ : D →+* B}
    (h : Clears j φ ψ) :
    Clears (C.comp j) (mapRingHom φ) (mapRingHom ψ) := by
  intro p
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨d,hd,x,hx⟩ := h a
    refine ⟨d,hd,monomial n x,?_⟩
    simp only [coe_mapRingHom,RingHom.comp_apply,map_monomial,map_C,C_mul_monomial,hx]
  | add p q hp hq =>
    obtain ⟨d,hd,x,hx⟩ := hp
    obtain ⟨e,he,y,hy⟩ := hq
    refine ⟨d*e,by rw [_root_.map_mul]; exact mul_ne_zero hd he,
      (C.comp j) e*x+(C.comp j) d*y,?_⟩
    rw [_root_.map_add,_root_.map_mul,_root_.map_mul,hx,hy,_root_.map_mul,
      _root_.map_mul,_root_.map_add]
    ring

theorem Clears.two {j : S.source →+* A} {φ : A →+* B} {ψ : D →+* B}
    (h : Clears j φ ψ) (p q : D) :
    ∃ d : S.source, S.value d ≠ 0 ∧ ∃ a b : A,
      φ a = φ (j d) * ψ p ∧ φ b = φ (j d) * ψ q := by
  obtain ⟨d,hd,x,hx⟩ := h p
  obtain ⟨e,he,y,hy⟩ := h q
  refine ⟨d*e,by rw [_root_.map_mul]; exact mul_ne_zero hd he,j e*x,j d*y,?_⟩
  simp only [_root_.map_mul,hx,hy]
  constructor <;> ring

theorem clears (S : Scale) : Clears (RingHom.id S.source) S.value S.ground.subtype := by
  intro x
  obtain ⟨d,hd,hn,he⟩ := x.property
  obtain ⟨e,he'⟩ := Small.lift hd
  obtain ⟨a,ha⟩ := Small.lift he
  exact ⟨e,he'.symm ▸ hn,a,by rw [RingHom.id_apply,he',ha]; rfl⟩

end Scale

end BoxMoments.Asymptotic
