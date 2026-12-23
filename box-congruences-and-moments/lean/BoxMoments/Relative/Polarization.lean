module

public import BoxMoments.Birational.Spread
public import BoxMoments.Sections.Height

/-!
# Background rules for rational divisor classes

The numerical space and the covering curves belong to the model before
the diagonal blowup. Heights are read on a resolution above it. One
may take the ample class upstairs to be the sum of the pulled back
polarization and an ample class. The big section rule uses this choice.

The rules below apply to arbitrary rational divisor classes. No class
list for a comparison, and no estimate on any member of a list, occurs
in the hypotheses.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Geometry Sections Birational

abbrev Div (n : ℕ) := Fin n → ℤ

variable {Ω : Type*} {Y : FixedPair} {u : Ω → Y.datum.Point}

structure Polarization {Y : FixedPair} (u : Ω → Y.datum.Point) where
  n : ℕ
  m : ℕ
  dim : ℕ
  pull : Div n →+ Div m
  monotone : Monotone pull
  classes : Div n →+ Sections.Space dim
  T : Theory Ω (Fin m)
  effective : Set (Sections.Space dim)
  covering : Set (Sections.Dual dim)
  duality : ∀ f : Sections.Dual dim, (∀ z ∈ effective, 0 ≤ f z) → f ∈ cone covering
  density : cone covering ⊆ closure (rays covering)
  A : Sections.Space dim
  ample : A ∈ interior (cone effective)
  metricA : Y.datum.Point → Frame
  reads : ∀ y, Sections.total (metricA y) = Y.hA y
  represents : Sections.Space dim → (Y.datum.Point → Frame) → Prop
  extend : ∀ a f, T.represents (pull a) f →
    ∃ g, represents (classes a) g ∧ ∀ z, g (u z) = f z
  trivial : represents 0 0
  tensor : ∀ {a b f g}, represents a f → represents b g → represents (a+b) (f+g)
  power : ∀ {a f}, represents a f → ∀ q : ℚ, represents ((q:ℝ) • a) ((q:ℝ) • f)
  big : ∀ {a f}, represents a f → ∀ η : ℚ, 0 < η →
    a + (η:ℝ) • A ∈ interior (cone effective) →
    Nonempty (Bundle Y.datum (fun y => f y + (η:ℝ) • metricA y))

namespace Polarization

variable (B : Polarization (Y := Y) u) {I : Type*}

def Good (a : Sections.Space B.dim) (f : Ω → Frame) : Prop :=
  ∃ g, B.represents a g ∧ ∀ z, g (u z) = f z

theorem global_sum (s : Finset I) (a : I → Sections.Space B.dim)
    (f : I → Y.datum.Point → Frame) (h : ∀ i, B.represents (a i) (f i)) :
    B.represents (∑ i ∈ s, a i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.trivial
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact B.tensor (h i) ih

variable {B} {a b : Sections.Space B.dim} {f g : Ω → Frame}

theorem Good.add (h : B.Good a f) (k : B.Good b g) : B.Good (a+b) (fun x => f x + g x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨G,hG,hg⟩ := k
  exact ⟨_,B.tensor hF hG,fun z => by rw [Pi.add_apply,he,hg]⟩

theorem Good.scale (h : B.Good a f) (t : ℝ) (ht : ∃ q : ℚ, (q:ℝ) = t) :
    B.Good (t • a) (fun x => t • f x) := by
  obtain ⟨q,rfl⟩ := ht
  obtain ⟨F,hF,he⟩ := h
  exact ⟨_,B.power hF q,fun z => by rw [Pi.smul_apply,he]⟩

theorem Good.sub (h : B.Good a f) (k : B.Good b g) : B.Good (a-b) (fun x => f x - g x) := by
  have hn (t : Frame) : (-1:ℝ) • t = -t := neg_one_smul ℝ t
  simpa only [hn,neg_one_smul,sub_eq_add_neg] using h.add (k.scale (-1) ⟨-1,by simp⟩)

theorem good_sum (s : Finset I) (a : I → Sections.Space B.dim) (f : I → Ω → Frame)
    (h : ∀ i, B.Good (a i) (f i)) :
    B.Good (∑ i ∈ s, a i) (fun z => ∑ i ∈ s, f i z) := by
  choose G hG he using h
  exact ⟨_,B.global_sum s a G hG,fun z => by simp only [Finset.sum_apply,he]⟩

end Polarization

end BoxMoments.Relative
