module

public import BoxMoments.Support.Places
public import BoxMoments.Support.Tensor

/-!
# Choosing lifts after the open has been fixed

First avoid the exceptional polynomial on an infinite arithmetic grid.
Each linear test can then be imposed by moving a single coefficient.
Previous tests exclude at most one integer each along that line, and
the exceptional polynomial excludes only finitely many.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial

namespace BoxMoments.Support

open Asymptotic

variable {K κ L : Type*} [Field K] [CharZero K]

theorem along_line (F : MvPolynomial κ K) {x : κ → K} (h : MvPolynomial.eval x F ≠ 0)
    (y : κ → K) :
    ∀ᶠ n : ℕ in atTop, MvPolynomial.eval (fun j => x j + n * y j) F ≠ 0 := by
  let g (j : κ) := C (x j) + X * C (y j)
  let G : K[X] := MvPolynomial.eval₂Hom C g F
  have he (b : K) : G.eval b = MvPolynomial.eval (fun j => x j + b * y j) F := by
    change evalRingHom b (MvPolynomial.eval₂Hom C g F) = _
    rw [MvPolynomial.map_eval₂Hom]
    apply MvPolynomial.eval₂Hom_congr _ _ rfl
    · ext
      simp
    · funext j
      simp [g]
      exact mul_comm _ _
  have hn : G ≠ 0 := by
    intro hG
    have hz := he 0
    simp [hG] at hz
    exact h hz.symm
  have hf := (finite_setOfPred_isRoot hn).preimage (Nat.cast_injective (R := K)).injOn
  obtain ⟨B,hB⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop B] with n hn
  rw [← he]
  exact fun hz => hn.not_ge (hB hz)

theorem arithmetic_grid (F : MvPolynomial κ K) (hf : F ≠ 0)
    (x : κ → K) {q : K} (hq : q ≠ 0) :
    ∃ k : κ → ℕ, MvPolynomial.eval (fun j => x j + k j * q) F ≠ 0 := by
  let grid (j : κ) (k : ℕ) := x j + k * q
  have hi (j : κ) : Function.Injective (grid j) := by
    intro a b hab
    exact Nat.cast_injective (mul_right_cancel₀ hq (add_left_cancel hab))
  by_contra! h
  refine hf (MvPolynomial.funext_set (fun j => Set.range (grid j))
    (fun j => Set.infinite_range_of_injective (hi j)) ?_)
  intro y hy
  choose k hk using fun j => hy j (Set.mem_univ _)
  rw [map_zero,show y = (fun j => x j + k j * q) from (funext hk).symm]
  exact h k

variable {S : Scale} {p : ℕ → ℕ}

def lift (a : κ → S.source) (q : S.source) (k : κ → ℕ) (j : κ) : S.source :=
  a j + (k j : S.source) * q

variable [Fintype κ]

def form (b a : κ → S.source) := ∑ j, b j * a j

theorem forms [Fintype L] (hp : Places p) {q : S.source} (hq : UnitAt p q)
    (a : κ → S.source) (b : L → κ → S.source) (hb : ∀ l, ∃ j, UnitAt p (b l j))
    (F : MvPolynomial κ S.ground) (hf : F ≠ 0) :
    ∃ k : κ → ℕ, MvPolynomial.eval (S.reduce ∘ lift a q k) F ≠ 0 ∧
      ∀ l, UnitAt p (form (b l) (lift a q k)) := by
  classical
  have step (s : Finset L) :
      ∃ k : κ → ℕ, MvPolynomial.eval (S.reduce ∘ lift a q k) F ≠ 0 ∧
        ∀ l ∈ s, UnitAt p (form (b l) (lift a q k)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨k,hk⟩ := arithmetic_grid F hf (S.reduce ∘ a) hq.nonzero
      exact ⟨k,by simpa only [Function.comp_def,lift,map_add,map_mul,map_natCast],
        by simp⟩
    | @insert l s _ ih =>
      obtain ⟨k,hk,hm⟩ := ih
      obtain ⟨j,hj⟩ := hb l
      let w (n : ℕ) (u : κ) := k u + if u = j then n else 0
      have he (n : ℕ) (u : κ) : lift a q (w n) u = lift a q k u +
          (n : S.source) * (if u = j then q else 0) := by
        by_cases hu : u = j <;> simp [lift,w,hu,add_mul,add_assoc]
      have hform (r : L) (n : ℕ) : form (b r) (lift a q (w n)) =
          form (b r) (lift a q k) + (n : S.source) * (b r j * q) := by
        unfold form
        simp_rw [he,mul_add,sum_add_distrib]
        simp [mul_ite,mul_left_comm]
      have hu : ∀ᶠ n : ℕ in atTop, ∀ r ∈ insert l s,
          UnitAt p (form (b r) (lift a q (w n))) := by
        refine (Finset.eventually_all _).mpr fun r hr => ?_
        simp_rw [hform]
        apply hp.affine
        rcases mem_insert.mp hr with rfl|hr
        · exact Or.inr (hj.mul hq hp)
        exact Or.inl (hm r hr)
      obtain ⟨n,hn,hf'⟩ := (hu.and (along_line F hk
        fun u => S.reduce (if u = j then q else 0))).exists
      refine ⟨w n,?_,hn⟩
      simpa only [Function.comp_def,he,map_add,map_mul,map_natCast] using hf'
  simpa using step univ

end BoxMoments.Support
