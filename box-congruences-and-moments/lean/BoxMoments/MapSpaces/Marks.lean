module

public import BoxMoments.MapSpaces.Shared

/-!
# Choosing regular marks and a common ring of definition

The open condition is one nonzero function on the source. Choose as
many points as required away from its zeros and all prescribed poles.
At these points the coefficients and every basis section are regular
simultaneously.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.MapSpaces

open Poles Curve

variable {α k F I : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {m : ℕ}

theorem choose_marks [Infinite α] [Fintype I] (D : I → α →₀ ℕ)
    {w : F} (hw : w ≠ 0) (m : ℕ) :
    ∃ q : Fin m ↪ α, (∀ i j, D i (q j) = 0) ∧
      ∀ j, (C.place (q j)).ord w ≤ 0 := by
  classical
  let s := C.finite_zeros hw
  obtain ⟨q,hq⟩ := sample ((univ.biUnion fun i => (D i).support) ∪ s.toFinset) m
  refine ⟨q,fun i j => ?_,fun j => ?_⟩
  · exact Finsupp.notMem_support_iff.mp fun h =>
      hq j (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
  exact le_of_not_gt fun h => hq j (mem_union_right _ (s.mem_toFinset.mpr h))

variable (C) (q : Fin m ↪ α)

def ringAt : Subalgebra k F where
  carrier := {x | ∀ p, (C.place (q p)).atLeast 0 x}
  algebraMap_mem' a p := (C.place (q p)).atLeast_const a
  zero_mem' p := (C.place (q p)).atLeast_zero _
  one_mem' p := (C.place (q p)).atLeast_one
  add_mem' := fun hx hy p => (hx p).add (hy p)
  mul_mem' := fun hx hy p => (hx p).mul_left (hy p)

def restrict (p : Fin m) : ringAt C q →ₐ[k] localRing (C.place (q p)) :=
  Subalgebra.inclusion (fun _ hx => hx p)

variable {C} (T : Uniformizers C)

def expansion (p : Fin m) : ringAt C q →ₐ[k] PowerSeries k :=
  (Taylor.expand (T (q p))).comp (restrict C q p)

theorem order (p : Fin m) (x : ringAt C q) (n : ℕ) (hx : x.val ≠ 0)
    (h : ∀ i < n, coeff i (expansion q T p x) = 0) :
    (n:ℤ) ≤ (C.place (q p)).ord x.val :=
  ((C.place _).atLeast_iff.mp ((Taylor.criterion (T (q p)) (restrict C q p x) n).mpr h)).resolve_left hx

def residue (p : Fin m) : ringAt C q →+* k :=
  constantCoeff.comp (expansion q T p).toRingHom

theorem nonzero (p : Fin m) (x : ringAt C q) (hx : x.val ≠ 0)
    (h : (C.place (q p)).ord x.val ≤ 0) : residue q T p x ≠ 0 := by
  intro hz
  have he := (Taylor.zero_iff (T (q p)) (restrict C q p x)).mp hz
  have hi : ((1:ℕ):ℤ) ≤ (C.place (q p)).ord x.val :=
    ((C.place _).atLeast_iff.mp he).resolve_left hx
  omega

end BoxMoments.MapSpaces
