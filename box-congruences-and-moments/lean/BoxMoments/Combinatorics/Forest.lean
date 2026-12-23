module

public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Sign alignment on a bipartite forest

An edge prescribes the difference of the two endpoint signs. To add a
constraint, flip every sign in one component of the graph cut at that
edge. This preserves all earlier constraints. We also deduce the precise
bound on the number of left vertices when each has two neighbours.
-/

@[expose] public section

open Finset SimpleGraph

namespace BoxMoments.Forest

variable {α β : Type*}

def arc (r : α → β → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl i, .inr j => r i j
  | _, _ => False

def graph (r : α → β → Prop) : SimpleGraph (α ⊕ β) := SimpleGraph.fromRel (arc r)

@[simp] theorem adjacent {r : α → β → Prop} {i : α} {j : β} :
    (graph r).Adj (.inl i) (.inr j) ↔ r i j := by
  simp [graph, fromRel_adj, arc]

theorem one_left [Subsingleton α] (r : α → β → Prop) : (graph r).IsAcyclic := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    have he : graph r = ⊥ := by
      ext x y
      cases x <;> cases y <;> first | exact isEmptyElim (α := α) (by assumption) | simp [graph, fromRel_adj, arc]
    rw [he]
    exact isAcyclic_bot
  | inr h =>
    obtain ⟨a⟩ := h
    refine IsAcyclic.anti (G' := starGraph (Sum.inl a)) ?_ (isAcyclic_starGraph _)
    intro x y hxy
    rw [graph, fromRel_adj] at hxy
    rw [starGraph_adj]
    refine ⟨hxy.1, ?_⟩
    cases x with
    | inl b => exact Or.inl (congrArg Sum.inl (Subsingleton.elim b a))
    | inr b =>
      cases y with
      | inl c => exact Or.inr (congrArg Sum.inl (Subsingleton.elim c a))
      | inr c => simp [arc] at hxy

variable {r : α → β → Prop}

def difference (v : α ⊕ β → Bool) (i : α) (j : β) :=
  Bool.xor (v (.inl i)) (v (.inr j))

theorem flip (h : (graph r).IsAcyclic) {i : α} {j : β} (he : r i j)
    (v : α ⊕ β → Bool) :
    ∃ u, difference u i j = !(difference v i j) ∧
      ∀ k l, r k l → (k, l) ≠ (i, j) → difference u k l = difference v k l := by
  classical
  let G := (graph r).deleteEdges {s(Sum.inl i, Sum.inr j)}
  let A (x : α ⊕ β) := G.Reachable (.inl i) x
  have hi : A (.inl i) := Reachable.rfl
  have hj : ¬ A (.inr j) :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h (adjacent.mpr he))
  let u (x : α ⊕ β) := if A x then !(v x) else v x
  refine ⟨u, ?_, ?_⟩
  · simp [u, difference, hi, hj]
  intro k l hkl hn
  have hadj : G.Adj (.inl k) (.inr l) := by
    rw [deleteEdges_adj]
    exact ⟨adjacent.mpr hkl, by simpa [Sym2.eq_iff] using hn⟩
  have hiff : A (.inl k) ↔ A (.inr l) :=
    ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  by_cases h1 : A (.inl k)
  · simp [difference, u, h1, hiff.mp h1]
  · simp [difference, u, h1, mt hiff.mpr h1]

theorem sign_constraints (h : (graph r).IsAcyclic) (σ : α → β → Bool)
    (s : Finset (α × β)) (hs : ∀ e ∈ s, r e.1 e.2) :
    ∃ v, ∀ e ∈ s, difference v e.1 e.2 = σ e.1 e.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert e s he ih =>
    obtain ⟨v, hv⟩ := ih (fun a ha => hs a (mem_insert_of_mem ha))
    rcases e with ⟨i,j⟩
    by_cases h0 : difference v i j = σ i j
    · refine ⟨v, fun e he => ?_⟩
      rcases mem_insert.mp he with rfl | he
      · exact h0
      · exact hv e he
    obtain ⟨u, hu, eq⟩ := flip h (hs _ (mem_insert_self _ _)) v
    refine ⟨u, fun e ha => ?_⟩
    rcases mem_insert.mp ha with rfl | ha
    · have hflip : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
      exact hu.trans (hflip _ _ h0)
    · exact (eq _ _ (hs e (mem_insert_of_mem ha)) (ne_of_mem_of_not_mem ha he)).trans (hv e ha)

variable [Fintype α] [Fintype β]

/-- One common list sign and one correction sign at each prime. -/
theorem align (h : (graph r).IsAcyclic) (σ : α → β → Bool) :
    ∃ (ε : β → Bool) (τ : α → Bool), ∀ i j, r i j → ε j = Bool.xor (τ i) (σ i j) := by
  classical
  let s := univ.filter (fun e : α × β => r e.1 e.2)
  obtain ⟨v, hv⟩ := sign_constraints h σ s (fun _ he => (mem_filter.mp he).2)
  refine ⟨fun j => v (.inr j), fun i => v (.inl i), fun i j hij => ?_⟩
  have he : difference v i j = σ i j := hv (i,j) (mem_filter.mpr ⟨mem_univ _, hij⟩)
  rw [← he, difference]
  simp

/-- The two selected neighbours can have any prescribed sign difference
at each prime. Complementing all signs leaves the differences unchanged. -/
theorem card_lt [Nonempty β] (h : (graph r).IsAcyclic)
    (h2 : ∀ i, ∃ j k, j ≠ k ∧ r i j ∧ r i k) : Fintype.card α < Fintype.card β := by
  classical
  choose j k he using h2
  let f (v : β → Bool) (i : α) := Bool.xor (v (j i)) (v (k i))
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨ε, τ, hv⟩ := align h (fun i b => if b = k i then v i else false)
    refine ⟨ε, ?_⟩
    funext i
    rcases he i with ⟨hne, hj, hk⟩
    simp [f, hv i _ hj, hv i _ hk, hne]
  have hn : ¬ Function.Injective f := by
    intro hi
    have heq : f (fun _ => false) = f (fun _ => true) := by ext; simp [f]
    obtain ⟨b⟩ := ‹Nonempty β›
    exact Bool.false_ne_true (congrFun (hi (a₁ := fun _ => false) (a₂ := fun _ => true) heq) b)
  have hc := Fintype.card_lt_of_surjective_not_injective f hs hn
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool] at hc
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hc

end BoxMoments.Forest
