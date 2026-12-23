module

public import BoxMoments.Asymptotic.Uniform
public import BoxMoments.Patches.Chart

/-!
# Translating a bounded-height chart back to the original intervals
-/

@[expose] public section

noncomputable section

open Polynomial Finset BoxMoments.Asymptotic

namespace BoxMoments.Patch

namespace Problem

variable (B : Problem) {d : ℕ} {γ : ℝ}

def shifted := B.E.image fun z => (z.1 - B.a, z.2 - B.b)

theorem shifted_card : B.shifted.card = B.E.card :=
  card_image_of_injective _ fun _ _ h => Prod.ext (sub_left_inj.mp (congrArg Prod.fst h))
    (sub_left_inj.mp (congrArg Prod.snd h))

theorem shifted_box (h : B.Valid d γ) : B.shifted ⊆ interval 0 B.H ×ˢ interval 0 B.K := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have hh := h.sites hw
  simp only [mem_product,interval,mem_Ico] at hh ⊢
  omega

def restore (z : ℤ × ℤ) := (z.1+B.a,z.2+B.b)

theorem restore_mem {z : ℤ × ℤ} (hz : z ∈ B.shifted) : B.restore z ∈ B.E := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  simpa [restore] using hw

theorem restore_injective : Function.Injective B.restore := fun _ _ h =>
  Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))

theorem area (h : B.Valid d γ) (hg : 0 < γ) : B.H*B.K ≤ B.N := by
  have hh := h.short.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr h.large.le) (show 1-γ ≤ 1 by linarith))
  rw [Real.rpow_one] at hh
  exact_mod_cast hh

end Problem

variable {B : Problem} {D A H : ℕ} {T : ℝ}

theorem lead_bound {p : ℤ[X]} (hp : SmallCoefficients H p) (a : ℤ)
    (h : 0 < p.natDegree) :
    0 < (p+C a).natDegree ∧ (p+C a).leadingCoeff.natAbs ≤ H := by
  rw [natDegree_add_C,add_comm,leadingCoeff_add_of_degree_lt
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp h))]
  exact ⟨h,hp _⟩

theorem translated_chart (ht : 1 < T) (h : Found B.shifted D (B.N^A) T) :
    ∃ F : Chart B D A, T ≤ (F.nodes.card:ℝ) := by
  obtain ⟨p,q,d,hd,hd',hp,hq,hp',hq',s,hs,hm,hg⟩ := h
  choose! t ht' using hg
  have h₁ (z) (hz : z ∈ s) : (liftQ p).eval (t z) = (d:ℚ)*z.1 := (ht' z hz).2.1
  have h₂ (z) (hz : z ∈ s) : (liftQ q).eval (t z) = (d:ℚ)*z.2 := (ht' z hz).2.2
  have hdq : (d:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  have he (x) (hx : x ∈ s) (y) (hy : y ∈ s)
      (he₁ : (liftQ p).eval (t x) = (liftQ p).eval (t y))
      (he₂ : (liftQ q).eval (t x) = (liftQ q).eval (t y)) : x = y := by
    rw [h₁ x hx,h₁ y hy] at he₁
    rw [h₂ x hx,h₂ y hy] at he₂
    exact Prod.ext (Int.cast_injective (mul_left_cancel₀ hdq he₁))
      (Int.cast_injective (mul_left_cancel₀ hdq he₂))
  have hi : Set.InjOn t s := fun x hx y hy hxy => he x hx y hy (by rw [hxy]) (by rw [hxy])
  have hn : 0 < p.natDegree ∨ 0 < q.natDegree := by
    by_contra! hu
    have hcard : 1 < s.card := by exact_mod_cast ht.trans_le hm
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hcard
    apply hne (he x hx y hy ?_ ?_)
    · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hu.1),liftQ,map_C,eval_C,eval_C]
    · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hu.2),liftQ,map_C,eval_C,eval_C]
  let r := Function.invFunOn t (s : Set (ℤ × ℤ))
  have hr (x) (hx : x ∈ s) : r (t x) = x := hi.leftInvOn_invFunOn hx
  have hdq' : (d.natAbs : ℚ) = d := by
    rw [← Int.cast_natCast,show (d.natAbs : ℤ) = d by omega]
  refine ⟨⟨p+C (d*B.a),q+C (d*B.b),by rwa [natDegree_add_C],by rwa [natDegree_add_C],
    d.natAbs,Int.natAbs_pos.mpr hd.ne',hd',hn.imp (lead_bound hp' _) (lead_bound hq' _),
    s.image t,B.restore ∘ r,?_,?_,?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rw [Function.comp_apply,hr z hz,hdq']
    simp only [liftQ,Polynomial.map_add,map_C,eval_add,eval_C,Int.coe_castRingHom,
      Problem.restore,Int.cast_add,Int.cast_mul,mul_add]
    exact congrArg (· + (d:ℚ) * B.a) (h₁ z hz)
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rw [Function.comp_apply,hr z hz,hdq']
    simp only [liftQ,Polynomial.map_add,map_C,eval_add,eval_C,Int.coe_castRingHom,
      Problem.restore,Int.cast_add,Int.cast_mul,mul_add]
    exact congrArg (· + (d:ℚ) * B.b) (h₂ z hz)
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rw [Function.comp_apply,hr z hz]
    exact B.restore_mem (hs hz)
  · intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simp only [Function.comp_apply,hr x hx,hr y hy] at huv
    exact congrArg t (B.restore_injective huv)
  · change T ≤ ((s.image t).card : ℝ)
    rwa [card_image_of_injOn hi]

/-- The bounded-degree support step in the first paragraph of Lemma 9.1. -/
def SupportSupply (d : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ D N₀ : ℕ, ∀ B : Problem,
    N₀ ≤ B.N → B.Valid d γ → Supported B.shifted D

theorem charts {d : ℕ} (hc : PlaneCount) (hs : SupportSupply d) : ChartSupply d := by
  intro γ α hg ha
  obtain ⟨D,N₀,hd⟩ := hs γ hg
  obtain ⟨C,A,N₁,h⟩ := uniform hc D ha
  obtain ⟨N₂,hn⟩ := power_threshold (show 0 < α/2 by positivity) 1
  refine ⟨C,A,max N₀ (max N₁ N₂),?_⟩
  intro B hb hv he
  exact translated_chart (hn _ (by omega)) (h B.N (by omega) _ _ hv.left hv.right
    (B.area hv hg) _ (B.shifted_box hv) (hd B (by omega) hv) (by rwa [B.shifted_card]))

end BoxMoments.Patch
