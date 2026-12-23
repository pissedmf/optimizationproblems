module

public import BoxMoments.Asymptotic.Field
public import BoxMoments.Witness.Closed

/-!
# A pole for a scalar with infinitely many values

A sequence of distinct elements has a transcendental image in the germ
field. Specialize the inverse image to zero and dominate that
specialization by a valuation ring. The base field is arbitrary.
-/

@[expose] public section

noncomputable section

open Filter Polynomial IsLocalRing

namespace BoxMoments.Poles

open Asymptotic

variable {k : Type*} [Field k]

abbrev Extension (k : Type*) := Germ (U : Filter ℕ) k

def germ : (ℕ → k) →+* Extension k := Germ.coeRingHom _

def inc : k →+* Extension k := germ.comp (Pi.constRingHom ℕ k)

theorem find {x : ℕ → k} (hx : Function.Injective x) {P : k[X]}
    (h : eval₂RingHom inc (germ x) P = 0) : P = 0 := by
  let a := eval₂RingHom (Pi.constRingHom ℕ k) x P
  have he : germ a = 0 := by
    change germ (eval₂ _ _ _) = _
    rw [Polynomial.hom_eval₂]
    exact h
  have hh : ∀ᶠ n in U, a n = 0 :=
    Germ.coe_eq.mp (show germ a = germ 0 by rwa [map_zero])
  by_contra hn
  apply ((Polynomial.finite_setOfPred_isRoot hn).preimage hx.injOn).notMem_hyperfilter
  apply hh.mono
  intro n hn
  change P.eval (x n) = 0
  change Pi.evalRingHom _ n (eval₂ (Pi.constRingHom ℕ k) x P) = 0 at hn
  rw [Polynomial.hom_eval₂,show (Pi.evalRingHom _ n).comp (Pi.constRingHom ℕ k) =
    RingHom.id k by rfl,eval₂_id] at hn
  exact hn

theorem pole {x : ℕ → k} (hx : Function.Injective x) :
    ∃ (V : ValuationSubring (Extension k)) (φ : k →+* V),
      V.subtype.comp φ = inc ∧ germ x ∉ V := by
  let f := eval₂RingHom inc (germ (fun n => (x n)⁻¹))
  let g := evalRingHom (0:k)
  have h : RingHom.ker f ≤ RingHom.ker g := by
    intro P hp
    have hz := find (inv_injective.comp hx) (P := P) (RingHom.mem_ker.mp hp)
    rw [hz]
    exact (RingHom.ker g).zero_mem
  have := RingHom.ker_isPrime g
  obtain ⟨V,ψ,hψ,he⟩ := Witness.specialize_at f (RingHom.ker g) h
  refine ⟨V,ψ.comp C,?_,?_⟩
  · ext z
    change (V.subtype.comp ψ) (C z) = _
    rw [hψ]
    exact eval₂_C _ _
  intro hm
  have hz : residue V (ψ X) = 0 := by
    change X ∈ RingHom.ker ((residue V).comp ψ)
    rw [he,RingHom.mem_ker]
    simp [g]
  have hn : germ x ≠ 0 := by
    intro hh
    exact (Set.finite_singleton (0:k) |>.preimage hx.injOn).notMem_hyperfilter
      (Germ.coe_eq.mp (show germ x = germ 0 by rwa [map_zero]))
  let u : V := ⟨germ x,hm⟩
  have hi : ψ X * u = 1 := by
    apply Subtype.ext
    change (V.subtype.comp ψ) X * germ x = 1
    rw [hψ]
    change eval₂ _ _ _ * germ x = _
    rw [eval₂_X]
    exact inv_mul_cancel₀ hn
  have hu := congrArg (residue V) hi
  rw [map_mul,hz,zero_mul,map_one] at hu
  exact zero_ne_one hu

end BoxMoments.Poles
