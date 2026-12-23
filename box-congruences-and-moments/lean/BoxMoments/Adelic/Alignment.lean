module

public import BoxMoments.Adelic.Construction
public import BoxMoments.Combinatorics.Forest
public import BoxMoments.Arithmetic.Orientation

/-!
# Alignment on the high levels

We first orient every list at one prime and use only the high part of
each subsum. A common reversal of that part preserves its order. The
low terms have order at most p², so they cost only a bounded factor
at small primes and nothing at all above the orientation cutoff.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.RationalData

namespace BoxMoments.Adelic

variable {n p a q : ℕ} {F : Finset ℕ} {c : Fin n → ZMod q}

def high (F : Finset ℕ) (c : Fin n → ZMod q) (p : ↥F) (i : Fin n) : Prop :=
  3 ≤ levels c p.val i

/-- Only primes having a high tied level are eligible. The graph is the
usual undirected bipartite graph, with prime and list vertices disjoint. -/
structure Admissible (F : Finset ℕ) (c : Fin n → ZMod q) : Prop where
  sub : F ⊆ q.primeFactors
  tied : ∀ p ∈ F, ∃ t, TiedHigh (levels c p) t
  forest : (Forest.graph (high F c)).IsAcyclic

theorem Admissible.card_lt [NeZero n] (h : Admissible F c) : F.card < n := by
  rw [← Fintype.card_coe F, ← Fintype.card_fin n]
  apply Forest.card_lt h.forest
  intro p
  obtain ⟨t, ht, i, j, hn, hi, hj⟩ := h.tied p.val p.property
  exact ⟨i, j, hn, ht.trans hi.ge, ht.trans hj.ge⟩

theorem admissible_empty (c : Fin n → ZMod q) : Admissible ∅ c :=
  ⟨empty_subset _, by simp, Forest.one_left _⟩

theorem signed_levels (σ : Fin n → Bool) (c : Fin n → ZMod q) :
    levels (signed σ c) = levels c := by
  funext p i
  cases he : σ i <;> simp [levels, exponent, signed, he]

theorem signed_retained (F : Finset ℕ) (σ : Fin n → Bool) (c : Fin n → ZMod q) :
    retained F (signed σ c) = retained F c := by
  rw [retained, signed_levels]
  rfl

theorem signed_phase (σ : Fin n → Bool) (c : Fin n → ZMod q) :
    (fun i => reciprocal (signed σ c i)) = orient σ (fun i => reciprocal (c i)) := by
  funext i x
  cases he : σ i <;> simp [signed, reciprocal, orient, he]

theorem signed_local (σ : Fin n → Bool) (c : Fin n → ZMod q) (p : ℕ) :
    localCoeff (signed σ c) p = signed σ (localCoeff c p) := by
  funext i
  cases he : σ i <;> simp [localCoeff, signed, he]

theorem reversed_order {σ ε : Fin n → Bool} {τ : Bool} (c : Fin n → ZMod q)
    (x : Fin n → ℤ) (I : Finset (Fin n)) (he : ∀ i ∈ I, ε i = Bool.xor τ (σ i)) :
    addOrderOf (∑ j ∈ I, orient σ (fun i => reciprocal (c i)) j (x j)) =
      addOrderOf (part (signed ε c) I x) := by
  unfold part
  cases τ
  · congr 1
    exact sum_congr rfl fun j hj => by
      cases h : σ j <;> simp [signed, reciprocal, orient, he j hj, h]
  · rw [← addOrderOf_neg (∑ j ∈ I, orient σ _ j (x j)), ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun j hj => by
      cases h : σ j <;> simp [signed, reciprocal, orient, he j hj, h]

def orientationLoss (n p : ℕ) :=
  if Orientation.limit (Fin n) < p then 1 else Orientation.limit (Fin n) ^ (n+2)

def orientationCost (n : ℕ) : ℝ :=
  ((Orientation.limit (Fin n) : ℝ) ^ (n+2)) ^ (Orientation.limit (Fin n) + 1)

theorem orientationLoss_one [NeZero n] (p : ℕ) : 1 ≤ orientationLoss n p := by
  unfold orientationLoss
  split
  · exact le_rfl
  · exact Nat.pow_pos Orientation.limit_pos

theorem absorb_low [NeZero n] {u v B : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hB : 3 ≤ B)
    (h : p^B ≤ (if Orientation.limit (Fin n) < p then 1
      else Orientation.limit (Fin n) ^ Fintype.card (Fin n)) * u)
    (hu : u ≤ max v (p^2)) :
    p^B ≤ orientationLoss n p * v := by
  unfold orientationLoss
  split_ifs at h ⊢ with hsmall
  · rw [one_mul] at h ⊢
    have hh : p^2 < p^B := Nat.pow_lt_pow_right hp.one_lt (by omega)
    exact (le_max_iff.mp (h.trans hu)).resolve_right hh.not_ge
  · rw [Fintype.card_fin] at h
    rw [pow_add, mul_assoc]
    refine h.trans (Nat.mul_le_mul_left _ (hu.trans (max_le ?_ ?_)))
    · exact Nat.le_mul_of_pos_left _ (pow_pos Orientation.limit_pos _)
    · exact (Nat.pow_le_pow_left (le_of_not_gt hsmall) _).trans (Nat.le_mul_of_pos_right _ hv)

theorem restore_low {b : Fin n → ℕ} {d : Fin n → ZMod (p^a)} {x : Fin n → ℤ}
    (hp : p.Prime) (ho : ∀ i, addOrderOf (d i) = p ^ b i)
    (hu : ∀ i, IsUnit (x i : ZMod (p^a))) (J : Finset (Fin n)) :
    addOrderOf (part d (J.filter (fun i => 3 ≤ b i)) x) ≤ max (addOrderOf (part d J x)) (p^2) := by
  let U := J.filter (fun i => 3 ≤ b i)
  let V := J.filter (fun i => ¬ 3 ≤ b i)
  have hv : V.sup b ≤ 2 := Finset.sup_le fun i hi => by have := (mem_filter.mp hi).2; omega
  have he : part d U x + part d V x = part d J x :=
    sum_filter_add_sum_filter_not J (fun i => 3 ≤ b i) (fun i => reciprocal (d i) (x i))
  have hd := Nat.le_of_dvd (pow_pos hp.pos _) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (kills_part ho hu hv))
  change addOrderOf (part d U x) ≤ _
  rw [eq_sub_iff_add_eq.mpr he]
  exact (sub_order_le hp _ _).trans (max_le_max le_rfl hd)

theorem orientationCost_one [NeZero n] : 1 ≤ orientationCost n :=
  one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.mpr Orientation.limit_pos))

theorem orientationLoss_bound [NeZero n] (P : Finset ℕ) :
    ((∏ p ∈ P, orientationLoss n p : ℕ) : ℝ) ≤ orientationCost n := by
  let B := Orientation.limit (Fin n)
  have hb : 0 < B := Orientation.limit_pos
  have he : (∏ p ∈ P, orientationLoss n p) =
      (∏ _p ∈ P ∩ range (B+1), B^(n+2)) := by
    rw [← prod_ite_mem]
    refine prod_congr rfl fun p _ => ?_
    simp only [orientationLoss, mem_range, Nat.lt_succ_iff, B, ← not_lt]
    split <;> simp_all only
  have hc : (P ∩ range (B+1)).card ≤ B+1 :=
    (card_le_card inter_subset_right).trans_eq (card_range _)
  rw [he, prod_const, Nat.cast_pow, Nat.cast_pow]
  exact pow_le_pow_right₀ (one_le_pow₀ (Nat.one_le_cast.mpr hb)) hc

variable {s : Fin n → Finset ℤ} {H : Fin n → ℕ} {u : Fin n → ℤ}

def Control (c : Fin n → ZMod q) (p : ℕ) (E : Finset (Fin n → ℤ)) (σ : Fin n → Bool) :=
  ∀ x ∈ E, ∀ J : Finset (Fin n), ∀ i ∈ J,
    p^(levels c p i) ≤ (if Orientation.limit (Fin n) < p then 1
      else Orientation.limit (Fin n) ^ Fintype.card (Fin n)) *
      addOrderOf (∑ j ∈ J, orient σ (fun i => reciprocal (localCoeff c p i)) j (x j))

theorem control [NeZero n] [NeZero q] (c : Fin n → ZMod q)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) (p : ℕ) (hpp : p ∈ q.primeFactors) :
    ∃ l : Fin n → ℤ → Orientation.Record (Fin n), ∀ v ∈ box (labels s l),
    ∃ σ, Control c p (box (piece s l v)) σ := by
  have hp := Nat.prime_of_mem_primeFactors hpp
  have : NeZero p := ⟨hp.ne_zero⟩
  refine Orientation.prime_power hp rfl s (fun i => reciprocal (localCoeff c p i))
    (fun i => p^(levels c p i)) (fun i => pow_dvd_pow p (levels_le c p i)) ?_
  intro i x hx
  rw [reciprocal_order _ (component_unit p (mem_units.mp (hs i hx)).2)]
  exact local_order c p hpp i

theorem high_control [NeZero n] [NeZero q] (hpp : p ∈ q.primeFactors)
    {σ ε : Fin n → Bool} {τ : Bool} {E : Finset (Fin n → ℤ)}
    (h : Control c p E σ) (he : ∀ i, 3 ≤ levels c p i → ε i = Bool.xor τ (σ i))
    (J : Finset (Fin n)) (hB : 3 ≤ J.sup (levels c p))
    {x : Fin n → ℤ} (hx : x ∈ E) (hu : ∀ i, IsUnit (x i : ZMod q)) :
    p^(J.sup (levels c p)) ≤ orientationLoss n p *
      addOrderOf (part (localCoeff (signed ε c) p) J x) := by
  have hp := Nat.prime_of_mem_primeFactors hpp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : J.Nonempty := by
    by_contra! h0
    simp [h0] at hB
  obtain ⟨i, hi, hb⟩ := exists_mem_eq_sup J hn (levels c p)
  let U := J.filter (fun i => 3 ≤ levels c p i)
  have hh := h x hx U i (mem_filter.mpr ⟨hi, hB.trans hb.le⟩)
  rw [← hb, reversed_order _ _ U (τ := τ) (ε := ε) (fun j hj => he j (mem_filter.mp hj).2),
    ← signed_local] at hh
  have ho := local_order (signed ε c) p hpp
  rw [signed_levels] at ho
  exact absorb_low hp (addOrderOf_pos _) hB hh
    (restore_low hp ho (fun i => component_unit p (hu i)) J)

section Refinement

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- Common refinement of the one-prime partitions. -/
def refineLabel (l : α → Fin n → ℤ → β) (i : Fin n) (x : ℤ) (a : α) := l a i x

theorem label_project {l : α → Fin n → ℤ → β} {v : Fin n → α → β}
    (hv : v ∈ box (labels s (refineLabel l))) (a : α) :
    (fun i => v i a) ∈ box (labels s (l a)) := by
  refine mem_box.mpr fun i => ?_
  obtain ⟨x, hx, he⟩ := mem_image.mp (mem_box.mp hv i)
  exact mem_image.mpr ⟨x, hx, congrFun he a⟩

theorem piece_project (l : α → Fin n → ℤ → β) (v : Fin n → α → β) (a : α) :
    box (piece s (refineLabel l) v) ⊆ box (piece s (l a) (fun i => v i a)) := by
  intro x hx
  refine mem_box.mpr fun i => ?_
  obtain ⟨hi, he⟩ := mem_piece.mp (mem_box.mp hx i)
  exact mem_piece.mpr ⟨hi, congrFun he a⟩

end Refinement

/-- The common sign depends on the occupied piece, but is independent of
the target, input point and subset. -/
theorem align [NeZero n] [NeZero q] (h : Admissible F c)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) :
    ∃ l : Fin n → ℤ → (↥F → Orientation.Record (Fin n)),
      ∀ v ∈ box (labels s l), ∃ ε, Aligned F (signed ε c) (orientationLoss n)
        (box (piece s l v)) := by
  choose l hl using fun p : ↥F => control c hs p.val (h.sub p.property)
  refine ⟨refineLabel l, fun v hv => ?_⟩
  choose σ hσ using fun p => hl p _ (label_project hv p)
  obtain ⟨ε, τ, hε⟩ := Forest.align h.forest σ
  refine ⟨ε, ?_⟩
  intro p hpp hp J ht x hx
  let r : ↥F := ⟨p,hp⟩
  rw [signed_levels] at ht ⊢
  have hu : ∀ i, IsUnit (x i : ZMod q) :=
    on_units hs x (mem_box.mpr fun i => (mem_piece.mp (mem_box.mp hx i)).1)
  exact high_control hpp (hσ r) (hε r) J ht.1 (piece_project l v r hx) hu

end BoxMoments.Adelic
