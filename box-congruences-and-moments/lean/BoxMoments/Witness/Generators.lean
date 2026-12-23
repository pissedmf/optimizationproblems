module

public import BoxMoments.Witness.Chart

/-!
# Finite integral witnesses and identities

Use the intersection of the contracted chart ideals without passing
to its radical. This gives exactly the same geometric zero locus and
identities with exponent one on the left hand side.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Witness

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}

def obstruction (Λ : Finset (ι → ℕ)) (K : ℕ) : Ideal (Base Λ) :=
  ⨅ s : Index ι K, (ideal Λ s).comap C

variable {L : Type*} [Field L] {φ : Base Λ →+* L}

theorem vanishes (h : Admits φ K) : obstruction Λ K ≤ RingHom.ker φ := by
  obtain ⟨a,ha,s,hs⟩ := h
  let w := (a (s.1,s.2.succ))⁻¹
  have hh : ideal Λ s ≤ RingHom.ker (input φ a w) := by
    rw [contains_iff,input_comp,input_table]
    refine ⟨ha,?_⟩
    simp [input,table,w,inv_mul_cancel₀ hs]
  intro b hb
  have hc : C b ∈ ideal Λ s := Ideal.mem_iInf.mp hb s
  have he := RingHom.mem_ker.mp (hh hc)
  rw [input,eval₂Hom_C] at he
  exact RingHom.mem_ker.mpr he

theorem path_iff [IsAlgClosed L] : Admits φ K ↔ obstruction Λ K ≤ RingHom.ker φ := by
  refine ⟨vanishes,fun h => ?_⟩
  by_contra hn
  have ht (s : Index ι K) : ∃ b ∈ (ideal Λ s).comap C, b ∉ RingHom.ker φ :=
    not_le_iff_exists_mem_notMem.mp (fun he => hn (projects s he))
  choose b hb he using ht
  have hh : (∏ s, b s) ∈ obstruction Λ K := by
    rw [obstruction,Ideal.mem_iInf]
    intro s
    obtain ⟨t,ht⟩ := dvd_prod_of_mem b (mem_univ s)
    rw [ht]
    exact Ideal.mul_mem_right _ _ (hb s)
  have hz := RingHom.mem_ker.mp (h hh)
  rw [map_prod] at hz
  exact (prod_ne_zero_iff.mpr fun s _ => fun hs => he s (RingHom.mem_ker.mpr hs)) hz

def tests (Λ : Finset (ι → ℕ)) (K : ℕ) : Finset (Base Λ) :=
  (Ideal.fg_of_isNoetherianRing (obstruction Λ K)).choose

theorem generates : Ideal.span (tests Λ K : Set (Base Λ)) = obstruction Λ K :=
  (Ideal.fg_of_isNoetherianRing (obstruction Λ K)).choose_spec

theorem criterion [IsAlgClosed L] :
    ¬Admits φ K ↔ ∃ b ∈ tests Λ K, φ b ≠ 0 := by
  rw [path_iff,← generates,Ideal.span_le]
  simp [Set.subset_def,RingHom.mem_ker]

theorem identity {b : Base Λ} (hb : b ∈ tests Λ K) (s : Index ι K) :
    ∃ (I : Finset (Targets Λ)) (Q : Targets Λ → Chart Λ K),
      C b = ∑ i ∈ I, Q i * equations Λ s i := by
  have hc : b ∈ obstruction Λ K := by
    rw [← generates]
    exact Ideal.subset_span hb
  have ht : C b ∈ ideal Λ s := Ideal.mem_iInf.mp hc s
  obtain ⟨Q,hQ⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ht
  exact ⟨Q.support,Q,hQ.symm⟩

end BoxMoments.Witness
