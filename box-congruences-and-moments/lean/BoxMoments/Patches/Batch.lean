module

public import BoxMoments.Patches.Merge

/-!
# One planar extraction with several composite tests

The regular equation can depend on the prime. The list of identities
requested in the output can include singular equations as well.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

abbrev SiteSet := Finset (ℤ × ℤ)
abbrev TestList := List (Form × ℕ)

structure Batch (N d : ℕ) (E : SiteSet) (T : TestList) : Prop where
  regular : LocalForms N d E
  count : T.length ≤ d
  tests : ∀ t ∈ T, t.2 ∣ N ∧ t.1.totalDegree ≤ d ∧ ∀ z ∈ E, satisfies t.2 t.1 z

def testsAt (T : TestList) (p : ℕ) : TestList :=
  T.map fun t => (t.1,t.2.factorization p)

variable {N d D A H K : ℕ} {γ : ℝ} {E : SiteSet} {T : TestList} {a b : ℤ}

theorem Batch.valid (h : Batch N d E T) (hn : 1 < N) (hh : 0 < H) (hk : 0 < K)
    (hv : (H:ℝ)*K ≤ (N:ℝ)^(1-γ)) (he : E ⊆ interval a H ×ˢ interval b K) :
    ∃ G, (Problem.mk N G a b H K E (testsAt T)).Valid d γ := by
  obtain ⟨G,hg,hw⟩ := h.regular.merge (by omega)
  refine ⟨G,hn,hh,hk,hv,hg,?_,he,fun z hz => (hw z hz).1,fun z hz => (hw z hz).2,?_⟩
  · intro p _
    refine ⟨by simpa [testsAt] using h.count,?_⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (h.tests s hs).2.1
  intro p _ t ht z hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact satisfies_iff.mpr ((Int.ofNat_dvd.mpr (Nat.ordProj_dvd s.2 p)).trans
    (satisfies_iff.mp ((h.tests s hs).2.2 z hz)))

structure PlanarPiece (E : SiteSet) (T : TestList) (D : ℕ) where
  P : ℤ[X]
  Q : ℤ[X]
  nodes : Finset ℤ
  point : ∀ x ∈ nodes, param P Q x ∈ E
  inj : Set.InjOn (param P Q) nodes
  first : P.natDegree ≤ D
  second : Q.natDegree ≤ D
  equations : ∀ t ∈ T, identityMod t.2 t.1 P Q

theorem degree_restore {P : ℤ[X]} (h : (P - C (P.eval 0)).natDegree ≤ D) : P.natDegree ≤ D :=
  (le_of_eq (congrArg natDegree (sub_add_cancel P (C (P.eval 0))).symm)).trans
    ((natDegree_add_le _ _).trans (max_le h (by simp)))

def Batch.chart (h : Batch N d E T) (hn : 0 < N) {G : Form}
    (W : (Problem.mk N G a b H K E (testsAt T)).Piece D A) : PlanarPiece E T D where
  P := W.P
  Q := W.Q
  nodes := W.T
  point := W.included
  inj := W.distinct
  first := degree_restore W.first.degree
  second := degree_restore W.second.degree
  equations := by
    intro t ht
    have hd := (h.tests _ ht).1
    refine assemble_identity (Nat.pos_of_dvd_of_pos hd hn) ?_
    intro p hp
    exact W.localTests p (Nat.primeFactors_mono hd hn.ne' hp) (t.1,t.2.factorization p)
      (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem batches (h : IntegralSupply d) {α : ℝ} (hg : 0 < γ) (ha : 0 < α) :
    ∃ D N₀ : ℕ, ∀ {N H K : ℕ} {a b : ℤ} {E : SiteSet} {T : TestList}, N₀ ≤ N →
      1 < N → 0 < H → 0 < K → (H:ℝ)*K ≤ (N:ℝ)^(1-γ) →
      E ⊆ interval a H ×ˢ interval b K → Batch N d E T → (N:ℝ)^α ≤ E.card →
      ∃ W : PlanarPiece E T D, (N:ℝ)^(α/4) ≤ W.nodes.card := by
  obtain ⟨D,A,M,hm⟩ := h γ α hg ha
  refine ⟨D,M,?_⟩
  intro N H K a b E T hm' hn hh hk hv he hb hbig
  obtain ⟨G,hG⟩ := hb.valid hn hh hk hv he
  obtain ⟨W,hw⟩ := hm _ hm' hG hbig
  exact ⟨hb.chart (by omega) W,hw⟩

end BoxMoments.Patch
