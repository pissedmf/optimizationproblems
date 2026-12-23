module

public import BoxMoments.Analysis.RegularCover
public import BoxMoments.Widths.Pairs
public import BoxMoments.Widths.Target

/-!
# Conditioning both lists on the same local dilations

The first list chooses the dilations. Both lists are then split by their
labels. The multiplicity of this cover is independent of the point.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {q k l : ℕ} {a b : Input q} {B ε A : ℝ}

def Input.cut (a : Input q) (s : Finset ℤ) (h : s ⊆ a.s) : Input q :=
  {a with s := s, sub := h.trans a.sub}

theorem cut_square (s : Finset ℤ) (h : s ⊆ a.s) :
    (a.cut s h).square ≤ a.square := mass_mono h _

def focus (a : Input q) (z : ℤ → ZMod q) (d : Dilations q) :=
  a.s.filter (fun x => d ∈ keep (z x))

def part (a : Input q) (d : Dilations q) (t : Label q) :=
  a.s.filter (fun x => mark d (a.phase x) = t)

theorem focus_cover {z : ℤ → ZMod q} (hz : ∀ x ∈ a.s, GoodAnchor (z x)) :
    RegularCover a.s (choices q) (focus a z) (kept q) := by
  refine ⟨fun _ _ => filter_subset _ _, fun x hx => ?_⟩
  rw [← keep_size (hz x hx)]
  congr 1
  ext d
  simp [choices,focus,hx]

theorem part_cover (a : Input q) (d : Dilations q) :
    RegularCover a.s (tags q) (part a d) 1 := by
  refine ⟨fun _ _ => filter_subset _ _, fun x hx => ?_⟩
  have he : ((tags q).filter fun t => x ∈ part a d t) = {mark d (a.phase x)} := by
    ext t
    simp [tags,part,hx,eq_comm]
  rw [he,card_singleton]

def Same (a : Input q) (d : Dilations q) :=
  ∀ x ∈ a.s, ∀ y ∈ a.s, mark d (a.phase x) = mark d (a.phase y)

theorem part_same (a : Input q) (d : Dilations q) (t : Label q) :
    Same (a.cut (part a d t) (filter_subset _ _)) d :=
  fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def cost (a b : Input q) (k l : ℕ) (ε A : ℝ) :=
  scaleTerm q (a.length^k * b.length^l) (a.square^k * b.square^l) ε A

theorem cost_nonneg (a b : Input q) (k l : ℕ) (hA : 0 ≤ A) :
    0 ≤ cost a b k l ε A := scale_nonneg
  (mul_nonneg (pow_nonneg (zero_le_one.trans a.length_one) _)
    (pow_nonneg (zero_le_one.trans b.length_one) _))
  (mul_nonneg (pow_nonneg a.square_nonneg _) (pow_nonneg b.square_nonneg _)) hA

theorem cost_swap (a b : Input q) (k l : ℕ) :
    cost b a l k ε A = cost a b k l ε A := by
  rw [cost,cost,mul_comm (b.length^_),mul_comm (b.square^_)]

theorem cost_cut (s : Finset ℤ) (h : s ⊆ a.s) (hA : 0 ≤ A) :
    cost (a.cut s h) b k l ε A ≤ cost a b k l ε A := by
  unfold cost scaleTerm
  have ha := zero_le_one.trans a.length_one
  have hb := zero_le_one.trans b.length_one
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Input.square_nonneg _) (cut_square s h) k)
      (pow_nonneg b.square_nonneg _))
    (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg
      (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) ε)) (density_nonneg _ _))

variable [NeZero q]

def pairPower (a b : Input q) (k l : ℕ) :=
  (∑ u, (a.value u)^k * (b.value u)^l) / (q : ℝ)

theorem power_swap (a b : Input q) (k l : ℕ) :
    pairPower b a l k = pairPower a b k l := by
  simp only [pairPower,mul_comm]

theorem power_eq (a b : Input q) (k l : ℕ) :
    pairPower a b k l =
      weightedMoment k (wave a.s a.phase a.w) (fun u => (b.value u)^l) := by
  simp only [pairPower,weightedMoment,Input.value,pow_mul]

theorem cover_bound {β : Type*} {t : Finset β} {S : β → Finset ℤ} {R : ℕ} {L : ℝ}
    (h : RegularCover a.s t S R) (hk : 0 < k) (hR : 0 < R)
    (hL : (t.card:ℝ) ≤ L * R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ i (hi : i ∈ t), let a' := a.cut (S i) (h.sub i hi)
      pairPower a' b k l ≤ B * cost a' b k l ε A) :
    pairPower a b k l ≤ L^(2*k) * (B * cost a b k l ε A) := by
  rw [power_eq]
  refine h.bound hk hR hL (mul_nonneg hB (cost_nonneg _ _ _ _ hA))
    _ _ _ (fun u => pow_nonneg (b.value_nonneg u) _) (fun i hi => ?_)
  have he := hc i hi
  dsimp only at he
  rw [power_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (cost_cut _ _ hA) hB)

def arcFactor (q : ℕ) : ℝ := 32^q.primeFactors.card * 4

theorem arc_nonneg (q : ℕ) : 0 ≤ arcFactor q := by unfold arcFactor; positivity

def coverFactor (q k l : ℕ) :=
  (5^q.primeFactors.card:ℝ)^(2*k) * arcFactor q^(2*k) * arcFactor q^(2*l)

theorem covered {z : ℤ → ZMod q} (hz : ∀ x ∈ a.s, GoodAnchor (z x)) (hk : 0 < k)
    (hl : 0 < l) (hA : 0 ≤ A)
    (hc : ∀ (d : Dilations q) (s t : Finset ℤ) (hs : s ⊆ a.s) (ht : t ⊆ b.s),
      (∀ x ∈ s, d ∈ keep (z x)) → Same (a.cut s hs) d → Same (b.cut t ht) d →
      pairPower (a.cut s hs) (b.cut t ht) k l ≤ cost (a.cut s hs) (b.cut t ht) k l ε A) :
    pairPower a b k l ≤ coverFactor q k l * cost a b k l ε A := by
  have ha : ((tags q).card:ℝ) ≤ arcFactor q * ((1:ℕ):ℝ) := by
    simp [tag_card,arcFactor]
  have hd : ((choices q).card:ℝ) ≤ 5^q.primeFactors.card * (kept q:ℝ) := by
    exact_mod_cast choices_le q
  have hn := arc_nonneg q
  rw [coverFactor,mul_assoc ((5^q.primeFactors.card:ℝ)^(2*k)),mul_assoc]
  refine cover_bound (focus_cover hz) hk (kept_pos q) hd hA (mul_nonneg (pow_nonneg hn (2*k)) (pow_nonneg hn (2*l))) ?_
  intro d hmem
  dsimp only
  rw [mul_assoc]
  let a' := a.cut (focus a z d) ((focus_cover hz).sub d hmem)
  refine cover_bound (part_cover a' d) hk Nat.one_pos ha hA (pow_nonneg hn (2*l)) ?_
  intro i hi
  dsimp only
  rw [← power_swap,← cost_swap,← one_mul (cost _ _ _ _ _ _)]
  refine cover_bound (part_cover b d) hl Nat.one_pos ha hA zero_le_one ?_
  intro j hj
  dsimp only
  rw [one_mul,power_swap,cost_swap]
  have hs := ((part_cover a' d).sub i hi).trans ((focus_cover hz).sub d hmem)
  exact hc d (part a' d i) (part b d j) hs ((part_cover b d).sub j hj)
    (fun x hx => (mem_filter.mp ((part_cover a' d).sub i hi hx)).2)
    (part_same a' d i) (part_same b d j)

end BoxMoments.Widths
