module

public import BoxMoments.Rees.Descend

/-!
# Finite generation without a finiteness assumption on the ambient ring

We work in the Laurent algebra over the full fraction field. Only
the supports of F, G, FG and a fixed list of homogeneous elements
will be needed to impose the relations in Raw.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Rees

open Pairing.Local.Ratio

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [CharZero K] [Algebra ℚ K]

abbrev Sub (K : Type*) [Field K] [Algebra ℚ K] := Subalgebra ℚ (Laurent K)

def Generate (B : Filtration R) (T : Sub K → Prop) : Prop :=
  ∃ s : Finset (Laurent K), (∀ f ∈ s, B.Good f) ∧
    ∀ S : Sub K, (∀ f ∈ s, f ∈ S) → T S

namespace Generate

variable {B : Filtration R} {T U : Sub K → Prop}

theorem run (h : Generate B T) :
    ∃ S : Sub K, Algebra.FiniteType ℚ S ∧ (∀ f ∈ S, B.Good f) ∧ T S := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨Algebra.adjoin ℚ (s : Set (Laurent K)),
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet,
    fun _ hf => Filtration.Good.adjoin (s := s) hs hf,ht _ fun _ hf => Algebra.subset_adjoin hf⟩

omit [CharZero K] in
theorem single {f : Laurent K} (h : B.Good f) : Generate B (fun S => f ∈ S) := by
  classical
  exact ⟨{f},by simpa,fun _ hf => hf _ (mem_singleton_self _)⟩

omit [CharZero K] in
theorem and (h : Generate B T) (g : Generate B U) : Generate B (fun S => T S ∧ U S) := by
  classical
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨v,hv,hu⟩ := g
  exact ⟨s ∪ v,fun f hf => (mem_union.mp hf).elim (hs f) (hv f),fun S hh =>
    ⟨ht S (fun _ he => hh _ (mem_union_left _ he)),hu S (fun _ he => hh _ (mem_union_right _ he))⟩⟩

omit [CharZero K] in
theorem all {ι : Type*} (s : Finset ι) (p : ι → Sub K → Prop)
    (h : ∀ i ∈ s, Generate B (p i)) : Generate B (fun S => ∀ i ∈ s, p i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

omit [CharZero K] in
theorem polynomial (B : Filtration R) (F : R[X]) :
    Generate B (fun S : Sub K => ∃ f : S[X], f.map S.val.toRingHom = F.map (embed R K)) := by
  have h := all F.support (fun i (S : Sub K) => embed R K (F.coeff i) ∈ S)
    (fun _ _ => single (Filtration.Good.embed B _))
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s,hs,fun S hg => ?_⟩
  apply (mem_map_rangeS S.val.toRingHom).mpr
  intro i
  rw [coeff_map]
  by_cases hi : i ∈ F.support
  · exact ⟨⟨_,ht S hg _ hi⟩,rfl⟩
  rw [mem_support_iff,not_not] at hi
  rw [hi,map_zero]
  exact ⟨0,map_zero _⟩

def Divisible (F : R[X]) (d : Index) (S : Sub K) : Prop :=
  ∀ i, 0 < i → tag K d * embed R K (F.coeff i) ∈ S

omit [CharZero K] in
theorem positive (F : R[X]) {d : Index} (hd : changes F ≤ B.level d) :
    Generate B (Divisible (K := K) F d) := by
  have h := all (F.support.erase 0)
    (fun i (S : Sub K) => tag K d * embed R K (F.coeff i) ∈ S) (B := B) (by
      intro i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mem_erase.mp hi).1
      exact single (Filtration.Good.tagged (hd (change_mem F j))))
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s,hs,fun S hg i hi => ?_⟩
  by_cases hm : i ∈ F.support
  · exact ht S hg i (mem_erase.mpr ⟨hi.ne',hm⟩)
  rw [mem_support_iff,not_not] at hm
  rw [hm,map_zero,mul_zero]
  exact S.zero_mem

end Generate

end BoxMoments.Rees
