module

public import BoxMoments.Sections.Preserve
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Symmetrizing the comparison

Cyclic shifts of the sites suffice. A common resolution carries the
corrected first class, the other classes are permuted, and projection
to the identity copy recovers the classes on the original variety.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sections

variable {J : Type*} {r n m : ℕ} [NeZero r]

abbrev Index (r : ℕ) (J : Type*) := Option (Fin r × J)

def rotate (i : Fin r) : Index r J → Index r J
  | none => none
  | some (k,j) => some (k+i,j)

def average (X : Index r J → Space n) : Index r J → Space n
  | none => X none
  | some (_,j) => (r:ℝ)⁻¹ • ∑ i : Fin r, X (some (i,j))

theorem average_eq (X : Index r J → Space n) (a : Index r J) :
    average X a = (r:ℝ)⁻¹ • ∑ i : Fin r, X (rotate i a) := by
  cases a with
  | none =>
    have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    simp [average,rotate,sum_const,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hr]
  | some a =>
    obtain ⟨k,j⟩ := a
    exact congrArg ((r:ℝ)⁻¹ • ·)
      ((Equiv.sum_comp (Equiv.addLeft k) (fun i => X (some (i,j)))).symm)

structure Graph (T : Set (Space n)) (X : Index r J → Space n) (m : ℕ) where
  effective : Set (Space m)
  pull : Fin r → Space n →L[ℝ] Space m
  push : Space m →L[ℝ] Space n
  pull_ok : ∀ i, Set.MapsTo (pull i) T (cone effective)
  push_ok : Set.MapsTo push effective (cone T)
  cls : Index r J → Space m
  first : ∀ i, cls none - pull i (X none) ∈ cone effective
  others : ∀ i k j, pull i (X (some (k,j))) = cls (some (k+i,j))
  recover : ∀ a, push (cls a) = X a

namespace Graph

variable {T : Set (Space n)} {X : Index r J → Space n} (G : Graph T X m)

omit [NeZero r] in
include G in
theorem rotated (s : Finset (Index r J)) (w : Index r J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∑ i ∈ s, w i • X i ∈ cone T) (k : Fin r) :
    ∑ i ∈ s, w i • X (rotate k i) ∈ cone T := by
  have h : ∀ i, G.cls (rotate k i) - G.pull k (X i) ∈ cone G.effective := by
    rintro (_|⟨j,t⟩)
    · exact G.first k
    · rw [G.others,rotate,sub_self]
      exact zero_cone _
  have hv := compare_cone s w hw (G.pull k) (G.pull_ok k) X _ h hx
  have he := map_cone G.push G.push_ok hv
  simpa only [map_sum,map_smul,G.recover] using he

include G in
theorem symmetrize (s : Finset (Index r J)) (w : Index r J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∑ i ∈ s, w i • X i ∈ cone T) :
    ∑ i ∈ s, w i • average X i ∈ cone T := by
  have ha := sum_cone (s := univ) (fun k _ => G.rotated s w hw hx k)
  rw [sum_comm] at ha
  have he := scale_cone T (r:ℝ)⁻¹ (by positivity) _ ha
  rw [Finset.smul_sum] at he
  convert he using 1
  refine sum_congr rfl fun i _ => ?_
  rw [average_eq,smul_comm,Finset.smul_sum (s := univ) (r := w i)]

end Graph

end BoxMoments.Sections
