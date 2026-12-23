module

public import BoxMoments.Adelic.Certificates
public import BoxMoments.Analysis.Profile

/-!
# Local rules for stratifying the event

A rule has a finite range of ordinary stratum codes. Each code has its
own triangular labelling. The latter has no size bound and incurs no cost.
The certificate is required only on sets with fixed code, labels and target.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n q p a B w k : ℕ} {E : Finset (Fin n → ℤ)} {J : Finset (Fin n)}
  {c : Fin n → ZMod (p^a)} {b : Fin n → ℕ}

structure Rule (E : Finset (Fin n → ℤ)) (J : Finset (Fin n)) (p a : ℕ)
    (c : Fin n → ZMod (p^a)) (w k : ℕ) where
  code : (Fin n → ℤ) → ℕ
  lab : ℕ → Fin n → ℤ → ℕ
  size : ∀ x ∈ E, code x < k
  tri : ∀ u, Triangular (fibre E code u) (lab u)
  cert : ∀ u (F : Finset (Fin n → ℤ)) (t : ZMod (p^a)), F ⊆ fibre E code u →
    (∀ x ∈ F, ∀ y ∈ F, ∀ i, lab u i (x i) = lab u i (y i)) →
    (∀ x ∈ F, part c univ x = t) → Supports F J (p^(2*a)) w

def trivialRule (E : Finset (Fin n → ℤ)) (J : Finset (Fin n)) (p a : ℕ)
    (c : Fin n → ZMod (p^a)) : Rule E J p a c 1 1 where
  code := fun _ => 0
  lab := fun _ _ _ => 0
  size := fun _ _ => Nat.one_pos
  tri := fun _ _ _ _ _ _ _ => rfl
  cert := fun _ _ _ _ _ _ => supports_one _ _ _

/-- Start the scan at a level depending only on the code. -/
def scanRule (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod (p^a)))
    (code : (Fin n → ℤ) → ℕ) (start : ℕ → ℕ)
    (hs : ∀ x ∈ E, code x < k) (hr : ∀ x ∈ E, start (code x) ≤ J.sup b)
    (hk : ∀ x ∈ E, p^(start (code x)) • part c J x = 0)
    (h : ∀ u (F : Finset (Fin n → ℤ)) (t : ZMod (p^a)), F.Nonempty →
      F ⊆ fibre E code u → LocalFibre F J p (start u) b c →
      (∀ x ∈ F, part c univ x = t) → Supports F J (p^(2*a)) w) :
    Rule E J p a c w k where
  code := code
  lab := fun u i x => (mark p b c J (start u) i x).val
  size := hs
  tri := by
    intro u i x hx y hy he
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    have h1 := hk x hx
    have h2 := hk y hy
    rw [ex] at h1
    rw [ey] at h2
    exact congrArg ZMod.val (mark_eq ho (hu x hx) (hu y hy) h1 h2 he)
  cert := by
    intro u F t hf hl ht
    rcases F.eq_empty_or_nonempty with he | hn
    · exact ⟨0, fun x hx => by simp [he] at hx⟩
    apply h u F t hn hf _ ht
    refine ⟨hp, ho, ?_, fun x hx => hu x (mem_filter.mp (hf hx)).1, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨hx, ex⟩ := mem_filter.mp (hf hx)
      rw [← ex]
      exact hr x hx
    · intro x hx
      obtain ⟨hx, ex⟩ := mem_filter.mp (hf hx)
      rw [← ex]
      exact hk x hx
    · have : NeZero p := ⟨hp.ne_zero⟩
      intro x hx y hy i
      exact ZMod.val_injective _ (hl x hx y hy i)

/-- Exact order strata at ordinary primes. -/
def regularRule (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod (p^a)))
    (hw : ∀ x ∈ E, w ≤ p^precision b (exponent p (part c J x)) J) :
    Rule E J p a c w (J.sup b + 1) := by
  refine scanRule hp ho hu (fun x => exponent p (part c J x)) id
    (fun x hx => Nat.lt_succ_of_le (part_le hp ho (hu x hx) J))
    (fun x hx => part_le hp ho (hu x hx) J) ?_ ?_
  · intro x _
    simpa only [id_eq, ← (exponent_spec hp (part c J x)).2] using
      addOrderOf_nsmul_eq_zero (part c J x)
  intro u F t hn hf h ht
  apply Supports.weaken (h.best t ht _)
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hx, ex⟩ := mem_filter.mp (hf hx)
    rw [← ex]
    exact hw x hx
  · intro x hx
    rw [← (mem_filter.mp (hf hx)).2]
    exact (exponent_spec hp _).2.ge

/-- Only two strata are used, even when the local exponent is unbounded. -/
def largeRule (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod (p^a))) (J : Finset (Fin n)) :
    Rule E J p a c (p^((J.sup b + 1)/2)) 2 := by
  let B := J.sup b
  let code (x : Fin n → ℤ) := if p^(B/2) • part c J x = 0 then 0 else 1
  let start (u : ℕ) := if u = 0 then B/2 else B
  refine scanRule hp ho hu code start ?_ ?_ ?_ ?_
  · intro x _
    unfold code
    split <;> decide
  · intro x _
    change start _ ≤ B
    unfold start
    split <;> omega
  · intro x hx
    unfold start code
    split_ifs with hx' <;> first | exact hx' | exact kills_part ho (hu x hx) le_rfl | contradiction
  intro u F t _ hf h ht
  by_cases he : u = 0
  · have heq : J.sup b - start u = (J.sup b + 1)/2 := by
      simp only [start, he, ite_true, B]
      omega
    exact h.truncated.weaken (by rw [heq])
  · have : NeZero p := ⟨hp.ne_zero⟩
    apply Supports.lift (h := p^a) _ (pow_dvd_pow p (by omega))
    apply supports_raw c t h.unit ht
    intro x hx
    have hne : p^(B/2) • part c J x ≠ 0 := by
      intro h0
      apply he
      rw [← (mem_filter.mp (hf hx)).2]
      exact ite_eq_left h0
    have hlt : B / 2 < exponent p (part c J x) := by
      by_contra! hl
      exact hne (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by
        rw [(exponent_spec hp _).2]
        exact pow_dvd_pow p hl))
    rw [(exponent_spec hp _).2]
    exact Nat.pow_le_pow_right hp.pos (show (B+1)/2 ≤ _ by omega)

end BoxMoments.Adelic
