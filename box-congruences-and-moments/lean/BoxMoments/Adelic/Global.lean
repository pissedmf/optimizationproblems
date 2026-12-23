module

public import BoxMoments.Adelic.Design
public import BoxMoments.Adelic.Selection

/-!
# All prime and subset tests on a single fibre

Take the union of active prime sets and extend each local rule by its
trivial values. The code and every coordinate label are tuples indexed
by the same finite set of subsets and primes.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic.Plan

variable {n q : ℕ} {P : Finset ℕ} {E : Finset (Fin n → ℤ)}
  {a : ℕ → ℕ} {c : (p : ℕ) → Fin n → ZMod (p^a p)}
  {L : Fin n → ℝ} {C R ε K : ℝ} (t : ∀ J, Plan E P a c J L C R)

abbrev Codes := Finset (Fin n) → ↥(allPrimes t) → ℕ

def codes : Finset (Codes t) :=
  box (fun J => box fun p => range ((t J).k p.val))

def code (x : Fin n → ℤ) : Codes t :=
  fun J p => ((t J).rule p.val).code x

def lab (u : Codes t) (i : Fin n) (v : ℤ) : Codes t :=
  fun J p => ((t J).rule p.val).lab (u J p) i v

theorem code_mem (x : Fin n → ℤ) (hx : x ∈ E) : code t x ∈ codes t :=
  mem_box.mpr fun J => mem_box.mpr fun p => mem_range.mpr (((t J).rule p.val).size x hx)

theorem card_codes : ((codes t).card : ℝ) ≤ R^Fintype.card (Finset (Fin n)) := by
  have hh (J : Finset (Fin n)) : ((∏ p : ↥(allPrimes t), (t J).k p.val : ℕ) : ℝ) ≤ R := by
    rw [← prod_subtype (allPrimes t) (fun _ => Iff.rfl) (t J).k]
    exact ((t J).extend (subset_all t J)).1
  have ht := prod_le_prod₀ (s := univ) (fun J _ => by positivity :
    ∀ J ∈ univ, 0 ≤ ((∏ p : ↥(allPrimes t), (t J).k p.val : ℕ) : ℝ)) (fun J _ => hh J)
  rw [prod_const, card_univ, ← Nat.cast_prod] at ht
  simpa only [codes, card_box, card_range] using ht

theorem project {u : Codes t} {x : Fin n → ℤ} (hx : x ∈ fibre E (code t) u)
    (J : Finset (Fin n)) (p : ↥(allPrimes t)) :
    x ∈ fibre E ((t J).rule p.val).code (u J p) := by
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, congrFun (congrFun he J) p⟩

theorem triangular (u : Codes t) : Triangular (fibre E (code t) u) (lab t u) := by
  intro i x hx y hy he
  funext J p
  exact ((t J).rule p.val).tri _ i _ (project t hx J p) _ (project t hy J p) he

def slice (u : Codes t) (v : Fin n → Codes t) (z : (Fin n → ℤ) → ZMod q) (y : ZMod q) :=
  fibre (fibre (fibre E (code t) u) (labelVec (lab t u)) v) z y

theorem slice_sub (u : Codes t) (v : Fin n → Codes t) (z : (Fin n → ℤ) → ZMod q) (y : ZMod q) :
    slice t u v z y ⊆ E :=
  (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))

variable {z : (Fin n → ℤ) → ZMod q}

theorem supports (hd : ∀ p ∈ P, p^(a p) ∣ q)
    (hz : ∀ x ∈ E, ∀ p, ∀ hp : p ∈ P,
      part (c p) univ x = ZMod.castHom (hd p hp) _ (z x))
    (u : Codes t) (v : Fin n → Codes t) (y : ZMod q) (p : ↥(allPrimes t)) (J : Finset (Fin n)) :
    Supports (slice t u v z y) J (p.val^(2*a p.val)) ((t J).w p.val) := by
  let F := slice t u v z y
  have hp := all_subset t p.property
  apply ((t J).rule p.val).cert (u J p) F (ZMod.castHom (hd _ hp) _ y)
  · exact fun _ hx => project t (mem_filter.mp (mem_filter.mp hx).1).1 J p
  · intro x hx x' hx' i
    have eq := (mem_filter.mp (mem_filter.mp hx).1).2.trans
      (mem_filter.mp (mem_filter.mp hx').1).2.symm
    exact congrFun (congrFun (congrFun eq i) J) p
  · intro x hx
    rw [hz x (slice_sub t u v z y hx) p.val hp, (mem_filter.mp hx).2]

theorem count_slice {H : Fin n → ℕ} {u₀ : Fin n → ℤ}
    (hp : ∀ p ∈ P, p.Prime) (hq : 1 < q) (hd : ∀ p ∈ P, p^(a p) ∣ q)
    (hz : ∀ x ∈ E, ∀ p, ∀ h : p ∈ P,
      part (c p) univ x = ZMod.castHom (hd p h) _ (z x))
    (hc : 0 ≤ C) (he : E ⊆ sites u₀ H) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    (h : Leading.Tiled (fun _ : Fin n => 1) (C * smallLoss (Fin n)) ε K)
    (u : Codes t) (v : Fin n → Codes t) (y : ZMod q) :
    ((slice t u v z y).card : ℝ) ≤ (2 : ℝ)^(allPrimes t).card *
      (K * volume H ^ ε * ∏ i, sides H i / L i) := by
  choose f hf using supports t hd hz u v y
  have ht : Tests (slice t u v z y) (fun p : ↥(allPrimes t) => p.val)
      (fun p => 2*a p.val) (fun _ => 1) f (fun p J => (t J).w p.val) :=
    ⟨fun p => hp _ (all_subset t p.property), Subtype.val_injective,
      fun x hx p J => (hf p J x hx).1, fun x hx p J => ⟨J, (hf p J x hx).2⟩⟩
  rw [← Fintype.card_coe (allPrimes t)]
  refine select ht (Q := q^2) (one_lt_pow₀ hq (by decide)) ?_ hc
    ((slice_sub t u v z y).trans he) hl hh ?_ h
  · intro p
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (hd _ (all_subset t p.property)) _
  · intro J _
    rw [budget_one, ← Nat.cast_prod, ← prod_subtype (allPrimes t) (fun _ => Iff.rfl) (t J).w]
    exact ((t J).extend (subset_all t J)).2

end BoxMoments.Adelic.Plan
