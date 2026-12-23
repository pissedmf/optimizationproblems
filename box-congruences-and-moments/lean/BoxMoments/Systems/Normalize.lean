module

public import BoxMoments.Systems.Residual
public import BoxMoments.Polynomial.Incidence

/-!
# Normalization of polynomial paths at a valuation ring

Write each coefficient of positive index as a power of the same index.
Divide all the roots by a root of largest valuation (multiplicative
convention). The corresponding change of parameter makes all coefficients
integral and one positive-index coefficient exactly one.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Systems

variable {L ι : Type*} [Field L] [IsAlgClosed L] [Fintype ι] {K : ℕ}

theorem scale (V : ValuationSubring L) (a : ι × Fin K → L) (ha : ∃ j, a j ≠ 0) :
    ∃ t : L, (∀ j, a j * t ^ (j.2.val + 1) ∈ V) ∧ ∃ j, a j * t ^ (j.2.val + 1) = 1 := by
  choose b hb using fun j => IsAlgClosed.exists_pow_nat_eq (a j) (Nat.succ_pos j.2.val)
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun i => V.valuation (b i)) ⟨j,mem_univ _⟩
  have hn : b k ≠ 0 := by
    intro hz
    have ht := hk j (mem_univ j)
    rw [hz,Valuation.map_zero,nonpos_iff_eq_zero,V.valuation.zero_iff] at ht
    rw [← hb,ht,zero_pow (Nat.succ_pos _).ne'] at hj
    contradiction
  refine ⟨(b k)⁻¹,fun i => ?_,k,?_⟩
  · rw [← hb,← mul_pow]
    apply pow_mem
    obtain ⟨v,hv⟩ := (V.valuation_le_iff _ _).mp (hk i (mem_univ i))
    rw [← hv,mul_inv_cancel_right₀ hn]
    exact v.property
  rw [← hb,← mul_pow,mul_inv_cancel₀ hn,one_pow]

omit [IsAlgClosed L] [Fintype ι] in
theorem change_parameter (z : Path.Slots ι K → L) (t : L) (i : ι) :
    Path.paths (fun j => z j * t ^ j.2.val) i =
      compRingHom (C t * X) (Path.paths z i) := by
  simp [Path.paths,mul_pow,mul_assoc]

omit [IsAlgClosed L] [Fintype ι] in
theorem slots_nonzero (u : ι → L[X]) (hu : ∀ i, (u i).natDegree ≤ K)
    (hn : ¬∀ i, (u i).natDegree = 0) :
    ∃ j : ι × Fin K, (u j.1).coeff (j.2.val + 1) ≠ 0 := by
  by_contra! hz
  apply hn
  intro i
  conv_lhs => rw [← Path.paths_surjective _ hu]
  exact (Path.paths_constant _ i).mpr (fun k => hz (i,k))

theorem normalize (V : ValuationSubring L) (x : ι → ℤ) (u : ι → L[X])
    (hu : ∀ i, (u i).natDegree ≤ K) (hx : ∀ i, (u i).eval 0 = (x i : L))
    (hn : ¬∀ i, (u i).natDegree = 0) :
    ∃ (a : Path.Slots ι K → V) (t : L), (∀ i, a (i,0) = x i) ∧
      (∃ j : ι × Fin K, a (j.1,j.2.succ) = 1) ∧
      ∀ i, (Path.paths a i).map V.subtype = compRingHom (C t * X) (u i) := by
  obtain ⟨t,ht,j,hj⟩ := scale V _ (slots_nonzero u hu hn)
  let z (s : Path.Slots ι K) := (u s.1).coeff s.2.val
  have hg (i : ι) : z (i,0) * t ^ (0 : Fin (K+1)).val = (x i : L) := by
    simp [z,coeff_zero_eq_eval_zero,hx]
  have hm (s : Path.Slots ι K) : z s * t ^ s.2.val ∈ V := by
    obtain ⟨i,k⟩ := s
    induction k using Fin.cases with
    | zero =>
      change z (i,0) * t ^ (0 : Fin (K+1)).val ∈ V
      rw [hg]
      exact intCast_mem _ _
    | succ k => exact ht (i,k)
  let a := fun s => (⟨_,hm s⟩ : V)
  refine ⟨a,t,?_,⟨j,?_⟩,?_⟩
  · intro i
    apply Subtype.ext
    exact (hg i).trans (map_intCast V.subtype (x i)).symm
  · exact Subtype.ext hj
  intro i
  rw [Path.map_paths]
  change Path.paths (fun s => z s * t ^ s.2.val) i = _
  rw [change_parameter,show Path.paths z = u from Path.paths_surjective _ hu]

end BoxMoments.Systems
