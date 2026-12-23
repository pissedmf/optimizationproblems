module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The record scan and retained precision

All bounds are on integers, including the ceiling in Lemma 8.3.
An entry is recorded only when its order exponent strictly exceeds
the running level. The list of increments determines the best
order obtained by the disjoint-variable product tests.
-/

@[expose] public section

namespace BoxMoments.Records

/-- New digits exposed in the fixed order of the lists. -/
def scan (r : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => if r < b then (b - r) :: scan b bs else scan r bs

@[simp] theorem scan_nil (r : ℕ) : scan r [] = [] := rfl

theorem scan_nil_of_le {bs : List ℕ} {r : ℕ} (h : ∀ b ∈ bs, b ≤ r) : scan r bs = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.forall_mem_cons] at h
    simp [scan, not_lt.mpr h.1, ih h.2]

theorem scan_sum_le {bs : List ℕ} {r a : ℕ} (hr : r ≤ a)
    (h : ∀ b ∈ bs, b ≤ a) : r + (scan r bs).sum ≤ a := by
  induction bs generalizing r with
  | nil => simpa using hr
  | cons b bs ih =>
    rw [List.forall_mem_cons] at h
    rw [scan]
    split_ifs with hb
    · rw [List.sum_cons, ← add_assoc, Nat.add_sub_of_le hb.le]
      exact ih h.1 h.2
    exact ih hr h.2

theorem le_scan_sum {a : ℕ} {bs : List ℕ} (r : ℕ) (h : a ∈ bs) :
    a ≤ r + (scan r bs).sum := by
  induction bs generalizing r with
  | nil => simp at h
  | cons b bs ih =>
    rw [scan]
    rcases List.mem_cons.mp h with rfl | h
    · split
      · rw [List.sum_cons]
        omega
      · omega
    · split_ifs with hb
      · rw [List.sum_cons, ← add_assoc, Nat.add_sub_of_le hb.le]
        exact ih _ h
      exact ih _ h

theorem scan_sum {bs : List ℕ} {r a : ℕ} (hr : r ≤ a)
    (ha : a ∈ bs) (h : ∀ b ∈ bs, b ≤ a) : (scan r bs).sum = a - r := by
  have e := le_antisymm (scan_sum_le hr h) (le_scan_sum r ha)
  omega

theorem length_le (bs : List ℕ) (r : ℕ) : (scan r bs).length ≤ bs.length := by
  induction bs generalizing r with
  | nil => simp
  | cons b bs ih =>
    rw [scan]
    split
    · simpa only [List.length_cons, Nat.succ_le_succ_iff] using ih b
    · exact (ih r).trans (Nat.le_succ _)

theorem full_length {bs : List ℕ} {r : ℕ} (h : (scan r bs).length = bs.length) :
    (∀ b ∈ bs, r < b) ∧ bs.Nodup := by
  induction bs generalizing r with
  | nil => simp
  | cons b bs ih =>
    rw [scan] at h
    split_ifs at h with hb
    · simp only [List.length_cons, Nat.succ.injEq] at h
      obtain ⟨gt, nd⟩ := ih h
      refine ⟨List.forall_mem_cons.mpr ⟨hb, fun x hx => hb.trans (gt x hx)⟩,
        List.nodup_cons.mpr ⟨fun h' => (lt_irrefl b) (gt b h'), nd⟩⟩
    · have := length_le bs r
      rw [List.length_cons] at h
      omega

theorem length_of_tie {bs : List ℕ} (r : ℕ) (ht : ¬bs.Nodup) :
    (scan r bs).length ≤ bs.length - 1 := by
  have hlt := lt_of_le_of_ne (length_le bs r) (fun h => ht (full_length h).2)
  omega

theorem length_of_flat {bs : List ℕ} {a : ℕ} (r : ℕ) (h : ∀ b ∈ bs, b = 0 ∨ b = a) :
    (scan r bs).length ≤ 1 := by
  induction bs generalizing r with
  | nil => simp
  | cons b bs ih =>
    rw [List.forall_mem_cons] at h
    rw [scan]
    split_ifs with hb
    · have e : b = a := h.1.resolve_left (by omega)
      have hh (v : ℕ) (hv : v ∈ bs) : v ≤ b := by rcases h.2 v hv with hh | hh <;> omega
      simp [scan_nil_of_le hh]
    exact ih r h.2

/-- The order exponent at a new record is S + 2d, where S counts earlier digits. -/
def peak (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => max (S + 2*d) (peak (S+d) ds)

def best (r : ℕ) (ds : List ℕ) := max r (peak 0 ds)

/-- Induction giving the exact geometric series, with an arbitrary starting sum. -/
theorem geometric (ds : List ℕ) {S w : ℕ} (h : peak S ds ≤ w) :
    2 ^ ds.length * (S + ds.sum) + w ≤ 2 ^ ds.length * w + S := by
  induction ds generalizing S with
  | nil => simp [add_comm]
  | cons d ds ih =>
    rw [peak, max_le_iff] at h
    have ht := Nat.mul_le_mul_left 2 (ih h.2)
    rw [List.length_cons, List.sum_cons, pow_succ, ← add_assoc S d]
    nlinarith only [ht, h.1]

/-- n−1 permitted records give threshold ceil(2^(n−1) b / (2^n−1)). -/
def threshold (k b : ℕ) := (2 ^ k * b) ⌈/⌉ (2 ^ (k+1) - 1)

theorem retained (ds : List ℕ) {r k : ℕ} (hk : ds.length ≤ k) :
    threshold k (r + ds.sum) ≤ best r ds := by
  let w := best r ds
  have hw : r ≤ w := le_max_left _ _
  have hp : peak 0 ds ≤ w := le_max_right _ _
  have hg := geometric ds hp
  rw [zero_add, add_zero] at hg
  have hsw : ds.sum ≤ w := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) hg)
    (by positivity)
  have hpow : 2 ^ ds.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have he := Nat.mul_le_mul_right (w - ds.sum) hpow
  rw [Nat.mul_sub, Nat.mul_sub] at he
  have hg' : 2 ^ k * ds.sum + w ≤ 2 ^ k * w := by
    have h1 := Nat.mul_le_mul_left (2 ^ ds.length) hsw
    have h2 := Nat.mul_le_mul_left (2 ^ k) hsw
    omega
  have hpos : 0 < (2 : ℕ) ^ (k + 1) - 1 := by
    rw [pow_succ]
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  rw [threshold, ceilDiv_le_iff_le_mul hpos, pow_succ, Nat.sub_mul, one_mul, mul_add]
  change 2 ^ k * r + 2 ^ k * ds.sum ≤ 2 ^ k * 2 * w - w
  have hmul := Nat.mul_le_mul_left (2 ^ k) hw
  rw [mul_right_comm (2 ^ k) 2 w]
  omega

theorem retained_tie {bs : List ℕ} {r b : ℕ} (hr : r ≤ b)
    (hb : b ∈ bs) (h : ∀ t ∈ bs, t ≤ b) (ht : ¬bs.Nodup) :
    threshold (bs.length - 1) b ≤ best r (scan r bs) := by
  have t := retained (r := r) _ (length_of_tie r ht)
  rwa [scan_sum hr hb h, Nat.add_sub_of_le hr] at t

theorem retained_flat {bs : List ℕ} {r b : ℕ} (hr : r ≤ b)
    (hb : b ∈ bs) (h : ∀ t ∈ bs, t = 0 ∨ t = b) :
    (2 * b) ⌈/⌉ 3 ≤ best r (scan r bs) := by
  have t := retained (r := r) _ (length_of_flat r h)
  have hh (i : ℕ) (hi : i ∈ bs) : i ≤ b := by rcases h i hi with e | e <;> omega
  rw [scan_sum hr hb hh, Nat.add_sub_of_le hr] at t
  exact t

theorem threshold_small (k : ℕ) {b : ℕ} (hb : b ≤ 2) : b ≤ threshold k b := by
  have hp : 0 < (2 : ℕ)^k := by positivity
  have hd : 0 < (2 : ℕ)^(k+1) - 1 := by rw [pow_succ]; omega
  by_contra! h
  let w := threshold k b
  have hw : w < b := h
  have ht : 2^k * b ≤ (2^(k+1) - 1) * w := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  rw [pow_succ] at ht
  have he : w = 0 ∨ w = 1 := by omega
  rcases he with e | e
  · rw [e, mul_zero] at ht
    have : 0 < 2^k * b := Nat.mul_pos hp (by omega)
    omega
  · rw [e, mul_one, show b = 2 by omega] at ht
    omega

end BoxMoments.Records
