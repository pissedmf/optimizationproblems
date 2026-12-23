module

public import BoxMoments.Smooth.Sections

/-!
# Entering the prescribed open set

Start at a point where the exceptional polynomial is nonzero. Replace
the coefficients and the sites one coordinate block at a time. Repeated
sites are allowed.
-/

@[expose] public section

noncomputable section

open Polynomial Finset BoxMoments.Asymptotic

namespace BoxMoments.Smooth

variable {ι κ A B : Type*} [DecidableEq ι] [DecidableEq κ]

theorem replace_blocks [Fintype ι] (f : B → A) (s : ι → Finset B)
    (P : (ι → A) → Prop) (h : ∃ a, P a)
    (step : ∀ a, P a → ∀ i, ∃ b ∈ s i, P (Function.update a i (f b))) :
    ∃ b : ι → B, (∀ i, b i ∈ s i) ∧ P (f ∘ b) := by
  classical
  have hm (t : Finset ι) : ∃ a, P a ∧ ∀ i ∈ t, ∃ b ∈ s i, f b = a i := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := h
      exact ⟨a,ha,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨a,ha,ht⟩ := ih
      obtain ⟨b,hb,he⟩ := step a ha i
      refine ⟨_,he,fun j hj => ?_⟩
      by_cases hn : j = i
      · subst j
        exact ⟨_,hb,by rw [Function.update_self]⟩
      rw [Function.update_of_ne hn]
      exact ht j ((mem_insert.mp hj).resolve_left hn)
  obtain ⟨a,ha,ht⟩ := hm univ
  choose b hb he using fun i => ht i (mem_univ _)
  exact ⟨b,hb,by rwa [show f ∘ b = a from funext he]⟩

abbrev Variables (κ ι : Type*) := κ ⊕ (ι × Fin 2)

def coordinates (c : κ → Geo) (x : ι → Geo × Geo) : Variables κ ι → Geo :=
  Sum.elim c (fun e => pair (x e.1) e.2)

def point (x : ℤ × ℤ) : Geo × Geo := (x.1,x.2)

def value (P : MvPolynomial (Variables κ ι) Geo) (c : κ → Geo) (x : ι → Geo × Geo) :=
  MvPolynomial.eval (coordinates c x) P

variable {D : ℕ} {P : MvPolynomial (Variables κ ι) Geo}

omit [DecidableEq ι] [DecidableEq κ] in
theorem initial (h : P ≠ 0) : ∃ c x, value P c x ≠ 0 := by
  by_contra! he
  apply h
  apply MvPolynomial.funext
  intro f
  let c := fun i => f (.inl i)
  let x := fun i => (f (.inr (i,0)),f (.inr (i,1)))
  have hf : coordinates c x = f := by
    funext j
    rcases j with j|⟨j,k⟩
    · rfl
    fin_cases k <;> rfl
  rw [map_zero,← hf]
  exact he c x

theorem coefficient (hs : Sections P D) (c : κ → Geo) (x : ι → Geo × Geo)
    (h : value P c x ≠ 0) (i : κ) (s : Finset ℤ) (hc : D < s.card) :
    ∃ b ∈ s, value P (Function.update c i b) x ≠ 0 := by
  let f (j : Variables κ ι) : Geo[X][X] :=
    if j = .inl i then C X else CC (coordinates c x j)
  let R := MvPolynomial.eval₂Hom (C.comp C) f P
  have hd : Size R D := hs f fun j => by
    unfold f
    split
    · exact small_x
    exact small_scale _ _
  have he (t : Geo) : (R.coeff 0).eval t = value P (Function.update c i t) x := by
    have hf : (fun j => (f j).evalEval t 0) = coordinates (Function.update c i t) x := by
      funext j
      rcases j with k|k
      · by_cases hk : k = i <;> simp [f,coordinates,hk,evalEval_C]
      · simp [f,coordinates,evalEval_CC]
    have hh := section_eval f P t 0
    rw [hf] at hh
    unfold evalEval at hh
    rw [C_0,← coeff_zero_eq_eval_zero] at hh
    exact hh
  have hn : R.coeff 0 ≠ 0 := by
    intro hz
    have hh := he (c i)
    rw [hz,eval_zero,Function.update_eq_self] at hh
    exact h hh.symm
  obtain ⟨b,hb,hz⟩ := select_line hn ((hd.inner 0).trans_lt hc)
  exact ⟨b,hb,by rwa [he] at hz⟩

theorem site (hs : Sections P D) (c : κ → Geo) (x : ι → Geo × Geo)
    (h : value P c x ≠ 0) (i : ι) (s : Finset (ℤ × ℤ)) (hc : ¬ Supported s D) :
    ∃ z ∈ s, value P c (Function.update x i (point z)) ≠ 0 := by
  let f (j : Variables κ ι) : Geo[X][X] :=
    if j = .inr (i,0) then C X else if j = .inr (i,1) then X else CC (coordinates c x j)
  let R := MvPolynomial.eval₂Hom (C.comp C) f P
  have hd : Size R D := hs f fun j => by
    unfold f
    split_ifs
    · exact small_x
    · exact small_y
    · exact small_scale _ _
  have he (t u : Geo) : R.evalEval t u = value P c (Function.update x i (t,u)) := by
    have hf : (fun j => (f j).evalEval t u) = coordinates c (Function.update x i (t,u)) := by
      funext j
      rcases j with k|⟨k,l⟩
      · simp [f,coordinates,evalEval_CC]
      · fin_cases l <;> by_cases hk : k = i <;>
          simp [f,coordinates,hk,evalEval_C,pair]
    exact (section_eval f P t u).trans (by rw [hf]; rfl)
  have hn : R ≠ 0 := by
    intro hz
    have hh := he (x i).1 (x i).2
    rw [hz,evalEval_zero,Prod.mk.eta,Function.update_eq_self] at hh
    exact h hh.symm
  obtain ⟨b,hb,hz⟩ := select_plane hc hd hn
  rw [he] at hz
  exact ⟨b,hb,hz⟩

theorem avoid [Fintype κ] [Fintype ι] (hp : P ≠ 0) (hs : Sections P D)
    {T : Finset (ℤ × ℤ)} (ht : ¬ Supported T D)
    {s : κ → Finset ℤ} (hc : ∀ j, D < (s j).card) :
    ∃ (c : κ → ℤ) (x : ι → ℤ × ℤ), (∀ j, c j ∈ s j) ∧ (∀ i, x i ∈ T) ∧
      value P (fun j => c j) (point ∘ x) ≠ 0 := by
  obtain ⟨a,b,he⟩ := initial hp
  obtain ⟨c,hc,hh⟩ := replace_blocks (fun z : ℤ => (z:Geo)) s (fun c => value P c b ≠ 0)
    ⟨a,he⟩ (fun c h j => coefficient hs c b h j _ (hc j))
  obtain ⟨x,hx,hg⟩ := replace_blocks point (fun _ => T)
    (fun x => value P (fun j => c j) x ≠ 0) ⟨b,hh⟩ (fun x h i => site hs _ x h i _ ht)
  exact ⟨c,x,hc,hx,hg⟩

end BoxMoments.Smooth
