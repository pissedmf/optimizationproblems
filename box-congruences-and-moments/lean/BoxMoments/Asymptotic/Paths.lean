module

public import BoxMoments.Asymptotic.Plane

/-!
# From a short-box count to a moving first coordinate

One nonzero coefficient in the second variable excludes every vertical
path through a chosen site.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BoxMoments.Curves

namespace BoxMoments.Asymptotic

def PlaneCount : Prop :=
  ∀ D : ℕ, 0 < D → ∀ ε : ℝ, 0 < ε → ∃ K A, Path.Short (square D) K ε A

theorem moving_path {D K H L j : ℕ} {ε A : ℝ} {E : Finset (ℤ × ℤ)} {P : ℤ[X][X]}
    (h : Path.Short (square D) K ε A) (hs : Size P D) (hh : 0 < H) (hl : 0 < L)
    (he : E ⊆ interval 0 H ×ˢ interval 0 L)
    (hp : ∀ z ∈ E, P.evalEval z.1 z.2 = 0 ∧ (P.coeff j).eval z.1 ≠ 0)
    (hm : A * ((H:ℝ)*L)^ε < E.card) :
    ∃ u v : Geo[X], 0 < u.natDegree ∧ u.natDegree ≤ K ∧ v.natDegree ≤ K ∧
      aevalAeval u v (changeBase (Int.castRingHom Geo) P) = 0 := by
  have hf : ∀ i, 0 < ![H,L] i := by intro i; fin_cases i <;> assumption
  have ht : E.image pair ⊆ sites 0 ![H,L] := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := mem_product.mp (he hz)
    rw [sites,mem_box]
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hn : A * volume ![H,L] ^ ε < (E.image pair).card := by
    rw [card_image_of_injective _ pair_inj,volume,vol,Fin.prod_univ_two]
    exact hm
  have hq : ∀ a ∈ E.image pair, ∀ f ∈ [array P], Path.integralValue (square D) f a = 0 := by
    intro a ha f hfa
    obtain rfl := List.mem_singleton.mp hfa
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [eval_pair_int hs]
    exact (hp z hz).1
  obtain ⟨x,hx,w,hw,hw₀,i,hi⟩ := Path.path_of_many h hf ht hq hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have ha := hw₀.2 (array P) (List.mem_singleton.mpr rfl)
  rw [eval_pair_geo hs] at ha
  refine ⟨w 0,w 1,?_,hw 0,hw 1,ha⟩
  fin_cases i
  · exact hi
  apply Nat.pos_of_ne_zero
  intro h0
  have hc : w 0 = C (z.1 : Geo) := by
    rw [eq_C_of_natDegree_eq_zero h0,coeff_zero_eq_eval_zero,hw₀.1]
    rfl
  rw [hc] at ha
  exact vertical_exclusion (hp z hz).2 ha hi

structure Plane extends Family (ℤ × ℤ) where
  H : ℕ → ℕ
  L : ℕ → ℕ
  left : ∀ i, 0 < H i
  right : ∀ i, 0 < L i
  area : ∀ i, H i * L i ≤ S.N i
  inside : ∀ i, E i ⊆ interval 0 (H i) ×ˢ interval 0 (L i)

namespace Plane

variable (F : Plane)

abbrev x (z : F.Site) (i : ℕ) := (z.val i).1
abbrev y (z : F.Site) (i : ℕ) := (z.val i).2

theorem x_small (z : F.Site) : F.S.Small (liftInt (F.x z)) := by
  refine ⟨F.x z,rfl,1,?_⟩
  filter_upwards [z.property] with i hi
  have h := (mem_product.mp (F.inside i hi)).1
  rw [interval,mem_Ico] at h
  have hu := (Nat.le_mul_of_pos_right (F.H i) (F.right i)).trans (F.area i)
  unfold x
  rw [pow_one]
  omega

theorem y_small (z : F.Site) : F.S.Small (liftInt (F.y z)) := by
  refine ⟨F.y z,rfl,1,?_⟩
  filter_upwards [z.property] with i hi
  have h := (mem_product.mp (F.inside i hi)).2
  rw [interval,mem_Ico] at h
  have hu := (Nat.le_mul_of_pos_left (F.L i) (F.left i)).trans (F.area i)
  unfold y
  rw [pow_one]
  omega

def leftValue (z : F.Site) : F.S.ground := ⟨_,(F.x_small z).mem⟩
def rightValue (z : F.Site) : F.S.ground := ⟨_,(F.y_small z).mem⟩

theorem abundance (h : PlaneCount) {D : ℕ} {P : ℕ → ℤ[X][X]} (hs : ∀ i, Size (P i) D)
    {j : ℕ} (hp : ∀ᶠ z : F.Site in F.generic, ∀ᶠ i in U,
      (P i).evalEval (F.x z i) (F.y z i) = 0 ∧ ((P i).coeff j).eval (F.x z i) ≠ 0) :
    ∃ K : ℕ, ∀ᶠ i in U, ∃ u v : Geo[X], 0 < u.natDegree ∧ u.natDegree ≤ K ∧
      v.natDegree ≤ K ∧ aevalAeval u v (changeBase (Int.castRingHom Geo) (P i)) = 0 := by
  classical
  have ha := F.positive
  obtain ⟨K,A,hs'⟩ := h (D+1) (Nat.succ_pos _) (F.α/4) (by positivity)
  let t (i : ℕ) := (F.E i).filter fun a =>
    (P i).evalEval a.1 a.2 = 0 ∧ ((P i).coeff j).eval a.1 ≠ 0
  have hm : ∀ᶠ z : F.Site in F.generic, ∀ᶠ i in U, z.val i ∈ t i := by
    filter_upwards [hp] with z hz
    filter_upwards [hz,z.property] with i he hi
    exact mem_filter.mpr ⟨hi,he⟩
  refine ⟨K,?_⟩
  filter_upwards [F.transfer hm,F.S.compare (show F.α/4 < F.α/2 by linarith) A] with i he hi
  apply moving_path (j := j) (E := t i) hs'
    ⟨(hs i).outer.trans (Nat.le_succ D),fun j => ((hs i).inner j).trans (Nat.le_succ D)⟩
    (F.left i) (F.right i)
    ((filter_subset _ _).trans (F.inside i)) (fun _ h₁ => (mem_filter.mp h₁).2)
  have hu : (F.H i:ℝ)*F.L i ≤ F.S.N i := by exact_mod_cast F.area i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hu (by positivity)) hs'.nonneg) (hi.trans_le he)

end Plane

end BoxMoments.Asymptotic
