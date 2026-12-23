module

public import BoxMoments.Birational.Product
public import BoxMoments.Birational.Generators

/-!
# Removing an ideal which is a unit on the reduction open

On the allowed residues one of the integer generators is a p-adic
unit. At a good prime the norm of its ideal is one. At an excluded
prime the quotient of the two continuous ratios is strictly positive
on a compact product. The argument is uniform in all orders.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Metrics

variable {Ω I J : Type*} {p : ℕ} {s t : ℕ → Ω → ℝ} {f : Ω → I → ℤ} {g : Ω → J → ℤ}

def HasUnit (p : ℕ) (a : J → ℤ) := ∃ j, ¬p ∣ (a j).natAbs

theorem HasUnit.maximum {a : J → ℤ} (h : HasUnit p a) (hp : p.Prime)
    {k : J} (hk : ∀ j, size p (a j) ≤ size p (a k)) : size p (a k) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := h
  have he : size p (a j) = 1 := by
    have hu := (padicNorm.int_eq_one_iff (p := p) (a j)).mpr (by rwa [Int.natCast_dvd])
    rw [size,hu,Rat.cast_one]
  apply le_antisymm _ (he ▸ hk j)
  rw [size]
  exact_mod_cast padicNorm.of_int (p := p) (a k)

def Frames.at_prime (F : Frames s (fun _ _ => True) f) (hp : p.Prime) :
    Ratio (s p) (fun _ => True) f p := by
  by_cases h : p ∈ F.bad
  · exact F.other p h
  refine {
    X := Unit
    K := {()}
    compact := isCompact_singleton
    ratio := fun _ => 1
    cont := continuousOn_const
    pos := fun _ _ => one_pos
    represents := fun z _ => ?_ }
  obtain ⟨j,hj,hj'⟩ := F.integral p h hp z trivial
  exact ⟨(),rfl,j,by rw [one_mul,hj],hj'⟩

def Ratio.divide {h : Ω → Prop} {a b : Ω → ℝ} (hp : p.Prime)
    (F : Ratio (fun z => a z * b z) (fun _ => True) f p)
    (H : Ratio b (fun _ => True) g p) (hu : ∀ z, h z → HasUnit p (g z)) :
    Ratio a h f p where
  X := F.X × H.X
  K := F.K ×ˢ H.K
  compact := F.compact.prod H.compact
  ratio z := F.ratio z.1 / H.ratio z.2
  cont := by
    apply ContinuousOn.div
    · exact F.cont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    · exact H.cont.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    · exact fun _ hz => (H.pos _ hz.2).ne'
  pos _ hz := div_pos (F.pos _ hz.1) (H.pos _ hz.2)
  represents z hz := by
    obtain ⟨x,hx,i,he,hi⟩ := F.represents z trivial
    obtain ⟨y,hy,j,hj,hj'⟩ := H.represents z trivial
    have h₀ : H.ratio y * b z = 1 := hj.symm.trans ((hu z hz).maximum hp hj')
    refine ⟨(x,y),⟨hx,hy⟩,i,he.trans ?_,hi⟩
    change F.ratio x * (a z * b z) = F.ratio x / H.ratio y * a z
    rw [div_mul_eq_mul_div,eq_div_iff (H.pos y hy).ne']
    calc
      _ = F.ratio x * a z * (H.ratio y * b z) := by ring
      _ = _ := by rw [h₀,mul_one]

open Birational in
def remove_unit {h : ℕ → Ω → Prop} {E H : Section Ω}
    (A : Frames (E.product H).norm (fun _ _ => True) f)
    (B : Frames H.norm (fun _ _ => True) g)
    (hu : ∀ p, p.Prime → ∀ z, h p z → HasUnit p (g z)) :
    Frames E.norm h f where
  bad := (A.bad ∪ B.bad).filter Nat.Prime
  integral p hn hp z hz := by
    rw [mem_filter,mem_union,not_and_or,not_or] at hn
    obtain ⟨ha,hb⟩ := hn.resolve_right (not_not.mpr hp)
    obtain ⟨i,hi,hi'⟩ := A.integral p ha hp z trivial
    obtain ⟨j,hj,hj'⟩ := B.integral p hb hp z trivial
    have he := hj.symm.trans ((hu p hp z hz).maximum hp hj')
    exact ⟨i,hi.trans (show E.norm p z * H.norm p z = E.norm p z by rw [he,mul_one]),hi'⟩
  other p hn := by
    have hp := (mem_filter.mp hn).2
    exact Ratio.divide hp (A.at_prime hp) (B.at_prime hp) (hu p hp)
  positive p _ z _ := (E.effective.positive z).2 p

end BoxMoments.Metrics
