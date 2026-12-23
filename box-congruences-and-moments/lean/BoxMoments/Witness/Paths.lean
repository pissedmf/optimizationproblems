module

public import BoxMoments.Systems.Normalize
public import BoxMoments.Systems.Transfer

/-!
# Polynomial paths with universal parameters

Each point in parameter space specifies a square matrix of coefficients
and a base point. Everything is defined over the integers. The parameters
include the base point, so the same equations apply in every fibre.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Witness

open Systems

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
  {Λ : Finset (ι → ℕ)} {K : ℕ}

abbrev Vars (Λ : Finset (ι → ℕ)) := Entries Λ ⊕ ι
abbrev Base (Λ : Finset (ι → ℕ)) := MvPolynomial (Vars Λ) ℤ
abbrev Index (ι : Type*) (K : ℕ) := ι × Fin K

def coeff (φ : Base Λ →+* R) (j : Entries Λ) := φ (MvPolynomial.X (.inl j))
def point (φ : Base Λ →+* R) (i : ι) := φ (MvPolynomial.X (.inr i))

def eqn (φ : Base Λ →+* R) (j : Λ) (u : ι → R[X]) : R[X] :=
  ∑ e : Λ, C (coeff φ (j,e)) * monomials Λ u e

theorem map_eqn (φ : Base Λ →+* R) (j : Λ) (u : ι → R[X]) (f : R →+* S) :
    (eqn φ j u).map f = eqn (f.comp φ) j (mapRingHom f ∘ u) := by
  simp [eqn,coeff,monomials, Polynomial.map_sum,Polynomial.map_prod]

theorem map_at (φ : Base Λ →+* R) (j : Λ) (a : Path.Slots ι K → R) (f : R →+* S) :
    (eqn φ j (Path.paths a)).map f = eqn (f.comp φ) j (Path.paths (f ∘ a)) := by
  rw [map_eqn,show mapRingHom f ∘ Path.paths a = Path.paths (f ∘ a) from
    funext fun _ => Path.map_paths _ _ _]

theorem reparametrize (φ : Base Λ →+* R) (j : Λ) (u : ι → R[X]) (t : R) :
    compRingHom (C t * X) (eqn φ j u) =
      eqn φ j (compRingHom (C t * X) ∘ u) := by
  simp [eqn,monomials,map_sum,Polynomial.prod_comp]

structure Solution (φ : Base Λ →+* R) (a : Path.Slots ι K → R) : Prop where
  initial : ∀ i, a (i,0) = point φ i
  roots : ∀ j, eqn φ j (Path.paths a) = 0

variable {φ : Base Λ →+* R} {a : Path.Slots ι K → R}

theorem Solution.map (h : Solution φ a) (f : R →+* S) : Solution (f.comp φ) (f ∘ a) := by
  refine ⟨fun i => congrArg f (h.initial i),fun j => ?_⟩
  rw [← map_at,h.roots,Polynomial.map_zero]

theorem Solution.reflect (f : R →+* S) (hf : Function.Injective f)
    (h : Solution (f.comp φ) (f ∘ a)) : Solution φ a := by
  refine ⟨fun i => hf (h.initial i),fun j => ?_⟩
  apply Polynomial.map_injective _ hf
  rw [map_at,h.roots,Polynomial.map_zero]

def Admits (φ : Base Λ →+* R) (K : ℕ) : Prop :=
  ∃ a : Path.Slots ι K → R, Solution φ a ∧ ∃ j : Index ι K, a (j.1,j.2.succ) ≠ 0

theorem Admits.integral {L : Type*} [Field L] [IsAlgClosed L]
    {V : ValuationSubring L} {ψ : Base Λ →+* V} (h : Admits (V.subtype.comp ψ) K) :
    ∃ b : Path.Slots ι K → V, Solution ψ b ∧ ∃ j : Index ι K, b (j.1,j.2.succ) = 1 := by
  obtain ⟨a,ha,j,hj⟩ := h
  obtain ⟨t,ht,k,hk⟩ := Systems.scale V (fun s : Index ι K => a (s.1,s.2.succ)) ⟨j,hj⟩
  let u (s : Path.Slots ι K) := a s * t ^ s.2.val
  have h0 (i : ι) : u (i,0) = V.subtype (point ψ i) := by
    simpa only [u,Fin.val_zero,pow_zero,mul_one,point,RingHom.comp_apply] using ha.initial i
  have hh (s) : u s ∈ V := by
    obtain ⟨i,b⟩ := s
    induction b using Fin.cases with
    | zero => rw [h0]; exact (point ψ i).property
    | succ b => exact ht (i,b)
  let b := fun s => (⟨_,hh s⟩ : V)
  refine ⟨b,⟨fun i => Subtype.ext (h0 i),?_⟩,k,Subtype.ext hk⟩
  intro e
  apply Polynomial.map_injective V.subtype Subtype.val_injective
  rw [map_at,Polynomial.map_zero]
  have he : Path.paths (V.subtype ∘ b) = compRingHom (C t * X) ∘ Path.paths a :=
    funext (change_parameter a t)
  rw [he,← reparametrize,ha.roots,_root_.map_zero]

end BoxMoments.Witness
