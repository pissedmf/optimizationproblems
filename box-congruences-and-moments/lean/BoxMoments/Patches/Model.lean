module

public import BoxMoments.Patches.Tests

/-!
# Preserving all local tests

We use integer nodes and rational polynomials with common denominator M.
The prime set is the set of prime factors of NM. Its size enters only
through a bounded cost per prime.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

structure Model (B : Problem) (D : ℕ) where
  P : ℚ[X]
  Q : ℚ[X]
  degP : P.natDegree ≤ D
  degQ : Q.natDegree ≤ D
  M : ℕ
  positive : 0 < M
  intP : Cleared M P
  intQ : Cleared M Q
  nodes : Finset ℤ
  point : ℤ → ℤ × ℤ
  first : ∀ x ∈ nodes, P.eval (x : ℚ) = ((point x).1 : ℚ)
  second : ∀ x ∈ nodes, Q.eval (x : ℚ) = ((point x).2 : ℚ)
  included : ∀ x ∈ nodes, point x ∈ B.E
  distinct : Set.InjOn point nodes

def Problem.rules (B : Problem) (p : ℕ) : List (Form × ℕ) :=
  if p ∈ B.N.primeFactors then (B.G, B.N.factorization p) :: B.tests p else []

variable {B : Problem} {D d p : ℕ} {γ : ℝ}

theorem Problem.Valid.rules (h : B.Valid d γ) (p : ℕ) :
    (B.rules p).length ≤ d+1 ∧ ∀ t ∈ B.rules p,
      t.1.totalDegree ≤ d ∧ ∀ z ∈ B.E, satisfies (p^t.2) t.1 z := by
  rw [Problem.rules]
  split
  · next hp =>
    obtain ⟨hc,he⟩ := h.extra p hp
    refine ⟨Nat.succ_le_succ hc, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hm
    · refine ⟨h.degree, fun z hz => satisfies_iff.mpr ?_⟩
      exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd B.N p)).trans
        (satisfies_iff.mp (h.main z hz))
    · exact ⟨he t hm, h.localTests p hp t hm⟩
  · simp

namespace Model

variable (F : Model B D)

def Good (p : ℕ) (s : Finset ℤ) :=
  (s : Set ℤ).Pairwise (Joined p F.P 1) ∧ (s : Set ℤ).Pairwise (Joined p F.Q 1) ∧
  ∀ t ∈ B.rules p, (s : Set ℤ).Pairwise
    (Joined p (substitute F.P F.Q t.1) (tolerance p t.2))

def cap (d D : ℕ) := d*D + D + 1

theorem thin_one [Fact p.Prime] (h : B.Valid d γ) :
    Thin F.nodes (cap d D ^ (d+3)) (F.Good p) := by
  classical
  obtain ⟨hc,ht⟩ := h.rules p
  have hpos : 0 < cap d D := Nat.succ_pos _
  have hD : D ≤ cap d D := by unfold cap; omega
  have h1 := Thin.local_test (s := F.nodes) (p := p) (B := 1) hpos (F.degP.trans hD)
    (fun i hi => by rw [F.first i hi]; exact padicNorm.of_int _)
  have h2 := Thin.local_test (s := F.nodes) (p := p) (B := 1) hpos (F.degQ.trans hD)
    (fun i hi => by rw [F.second i hi]; exact padicNorm.of_int _)
  let T := (B.rules p).toFinset
  have hr := Thin.all (s := F.nodes) (C := cap d D) T
    (fun t s => (s : Set ℤ).Pairwise
      (Joined p (substitute F.P F.Q t.1) (tolerance p t.2))) fun t ht' => by
        obtain ⟨hd,htest⟩ := ht t (List.mem_toFinset.mp ht')
        refine Thin.local_test hpos ((degree_substitute hd F.degP F.degQ).trans
          (show d*D ≤ cap d D by unfold cap; omega)) ?_
        exact fun i hi => test_value (htest _ (F.included _ hi)) (F.first _ hi) (F.second _ hi)
  apply (h1.combine (h2.combine hr)).mono
  · have hlen : T.card ≤ d+1 := (List.toFinset_card_le _).trans hc
    rw [← pow_succ', ← pow_succ']
    exact Nat.pow_le_pow_right hpos (by omega)
  · intro s hs
    exact ⟨hs.1,hs.2.1,fun t ht => hs.2.2 _ (List.mem_toFinset.mpr ht)⟩

theorem common (h : B.Valid d γ) :
    ∃ s ⊆ F.nodes, F.nodes.card ≤ (cap d D ^ (d+3)) ^ (B.N*F.M).primeFactors.card * s.card ∧
      ∀ p ∈ (B.N*F.M).primeFactors, F.Good p s := by
  have hall := Thin.all (s := F.nodes) (C := cap d D ^ (d+3)) (B.N*F.M).primeFactors
    F.Good fun p hp => by
      let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
      exact F.thin_one h
  obtain ⟨s,hs,hc,hg⟩ := hall F.nodes Subset.rfl
  exact ⟨s,hs,hc,hg _ Subset.rfl⟩

end Model

end BoxMoments.Patch
