module

public import BoxMoments.Triples.Colours
public import BoxMoments.Triples.Profiles

/-!
# Exchanging copies preserves the collision and its weight

For each input the two entries are exchanged exactly when that sign is
negative. This is an involution on the space of pairs of triples.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.RationalData

namespace BoxMoments.Triples

abbrev Copies := Point × Point

def exchange (r : Reading) (e : Copies) : Copies :=
  (fun i => if sign r i then e.2 i else e.1 i,
   fun i => if sign r i then e.1 i else e.2 i)

theorem exchange_twice (r : Reading) : Function.Involutive (exchange r) := by
  intro e
  apply Prod.ext <;> funext i <;> cases hi : sign r i <;> simp [exchange,hi]

theorem exchange_weight (r : Reading) (E : Finset Copies) (w : Index → ℤ → ℂ) :
    cross (E.image (exchange r)) (tensor w) (tensor w) = cross E (tensor w) (tensor w) := by
  rw [cross,cross,sum_image (exchange_twice r).injective.injOn]
  refine sum_congr rfl fun e _ => ?_
  simp only [tensor,norm_prod,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases hi : sign r i <;> simp [exchange,hi,mul_comm]

variable {q : ℕ} {s : Index → Finset ℤ} {e : Copies} {c : Index → ZMod q}

theorem exchange_box (r : Reading) (hx : e.1 ∈ box s) (hy : e.2 ∈ box s) :
    (exchange r e).1 ∈ box s ∧ (exchange r e).2 ∈ box s := by
  constructor <;> apply mem_box.mpr <;> intro i <;>
    cases hi : sign r i <;> simp [exchange,hi,mem_box.mp hx i,mem_box.mp hy i]

def read (c : Index → ZMod q) (e : Copies) (r : Reading) :=
  part (signed (sign r) c) univ (exchange r e).1

theorem signed_value (c : Index → ZMod q) (r : Reading) (i : Index) (x : ℤ) :
    reciprocal (signed (sign r) c i) x =
      if sign r i then -reciprocal (c i) x else reciprocal (c i) x := by
  cases hi : sign r i <;> simp [reciprocal,signed,hi]

theorem read_eq (r : Reading) (h : part c univ e.1 = part c univ e.2) :
    read c e r = part (signed (sign r) c) univ (exchange r e).2 := by
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr h]
  unfold read part
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [signed_value,signed_value]
    cases hi : sign r i <;> simp [exchange,hi,sub_eq_add_neg,add_comm]

theorem exchange_collision (r : Reading) (h : e ∈ equalPairs (box s) (part c univ)) :
    exchange r e ∈ equalPairs (box s) (part (signed (sign r) c) univ) := by
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_equalPairs.mp h
  exact mem_equalPairs.mpr ⟨exchange_box _ hx hy,read_eq _ he⟩

theorem sign_cases (r : Reading) (k : Index) :
    ((sign r k ≠ sign (mate k r) k) ∧ ∀ i, i ≠ k → sign r i = sign (mate k r) i) ∨
    ((sign r k = sign (mate k r) k) ∧ ∀ i, i ≠ k → sign r i ≠ sign (mate k r) i) := by
  revert r k
  decide

def copied (c : Index → ZMod q) (e : Copies) (k : Index) :=
  reciprocal (c k) (e.1 k) + reciprocal (c k) (e.2 k)

theorem difference (r : Reading) (k : Index)
    (hk : sign r k ≠ sign (mate k r) k) (hs : ∀ i, i ≠ k → sign r i = sign (mate k r) i) :
    read c e r - read c e (mate k r) = if sign r k then -copied c e k else copied c e k := by
  unfold read part
  rw [← sum_sub_distrib,sum_eq_single_of_mem k (mem_univ k)]
  · rw [signed_value,signed_value]
    cases h : sign r k <;> cases h' : sign (mate k r) k <;>
      simp [copied,exchange,h,h',sub_eq_add_neg,add_comm] at hk ⊢
  · intro i _ hi
    rw [signed_value,signed_value]
    simp [exchange,hs i hi]

theorem combined (r : Reading) (k : Index) (h : part c univ e.1 = part c univ e.2)
    (hk : sign r k = sign (mate k r) k) (hs : ∀ i, i ≠ k → sign r i ≠ sign (mate k r) i) :
    read c e r + read c e (mate k r) = if sign r k then -copied c e k else copied c e k := by
  rw [read_eq (mate k r) h]
  unfold read part
  rw [← sum_add_distrib,sum_eq_single_of_mem k (mem_univ k)]
  · rw [signed_value,signed_value]
    cases h : sign r k <;> cases h' : sign (mate k r) k <;>
      simp [copied,exchange,h,h',add_comm] at hk ⊢
  · intro i _ hi
    have ht := hs i hi
    rw [signed_value,signed_value]
    cases h : sign r i <;> cases h' : sign (mate k r) i <;>
      simp [exchange,h,h'] at ht ⊢

end BoxMoments.Triples

namespace BoxMoments.Triples

variable {q p : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ} {e : Copies}

theorem copy_order (h : part c univ e.1 = part c univ e.2) (p : ℕ) (k : Index) (r : Reading) :
    exponent p (copied c e k) ≤ max (exponent p (read c e r)) (exponent p (read c e (mate k r))) := by
  have hs : exponent p (if sign r k then -copied c e k else copied c e k) =
      exponent p (copied c e k) := by split <;> simp [exponent_neg]
  rw [← hs]
  rcases sign_cases r k with ⟨hk,hr⟩|⟨hk,hr⟩
  · rw [← difference r k hk hr,sub_eq_add_neg]
    simpa only [exponent_neg] using exponent_add p (read c e r) (-read c e (mate k r))
  · rw [← combined r k h hk hr]
    exact exponent_add _ _ _

theorem separated (hp : p ∈ q.primeFactors) (h : Uniform c s)
    (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i : ZMod q)) (he : e ∈ equalPairs (box s) (part c univ)) :
    Separated (levels c p) (fun r => exponent p (read c e r)) (extra p) := by
  obtain ⟨⟨hx,hy⟩,heq⟩ := mem_equalPairs.mp he
  constructor
  · intro r
    have hr := order_le (c := signed (sign r) c) hp (hu _ (exchange_box r hx hy).1) univ
    rw [signed_levels] at hr
    exact hr
  · intro r ht
    have hr := tied_top (c := signed (sign r) c) hp (hu _ (exchange_box r hx hy).1)
    rw [signed_levels] at hr
    exact hr ht
  · intro i r
    exact (copy_bound h hp (hu _ hx) hx hy i).trans
      (Nat.add_le_add_right (copy_order heq p i r) _)

end BoxMoments.Triples
