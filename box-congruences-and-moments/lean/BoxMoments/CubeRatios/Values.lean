module

public import BoxMoments.CubeRatios.Targets

/-!
# A uniform set of possible quadratic quotients
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Patch Filter Finset

variable {p X Y G k : ℕ} {α : ℝ}

def pairs (p X Y : ℕ) (u : ZMod p) : SiteSet := by
  classical
  exact ((Icc (-(X:ℤ)) X) ×ˢ (Icc (-(Y:ℤ)) Y)).filter (admissible p 1 2 X Y u.val)

def values (p X Y : ℕ) (u : ZMod p) := (pairs p X Y u).image (ratio 1 2)

theorem in_pairs {x y : ℤ} {u : ZMod p} (hp : p.Prime)
    (hx : x.natAbs ≤ X) (hy : y.natAbs ≤ Y)
    (hu : IsUnit (x:ZMod p)) (hv : IsUnit (y:ZMod p))
    (he : (x:ZMod p) = u*(y:ZMod p)^2) : (x,y) ∈ pairs p X Y u := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩⟩,hx,hy,hu,hv,?_⟩
  rw [pow_one,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact he

def ValuesBound (G k : ℕ) (α : ℝ) :=
  ∀ {p X Y : ℕ}, p.Prime → p ≤ G^k → X*Y*G ≤ p →
    ∀ u : ZMod p, ((values p X Y u).card:ℝ) ≤ (G:ℝ)^α

theorem values_bound (h : FewValues 1 2) (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G in atTop, ValuesBound G k α := by
  classical
  obtain ⟨M,hm⟩ := h (1/k) (α/k) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop M] with G hg
  intro p X Y hp hn hv u
  let : Fact p.Prime := ⟨hp⟩
  rcases (pairs p X Y u).eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp only [values,he,image_empty,card_empty,Nat.cast_zero]
    positivity
  have hw : ∀ z ∈ pairs p X Y u, admissible p 1 2 X Y u.val z :=
    fun _ hz => (mem_filter.mp hz).2
  obtain ⟨hx,hy,h₁,h₂,he⟩ := hw z hz
  have hu : IsUnit ((u.val:ℤ):ZMod p) :=
    isUnit_of_mul_isUnit_left (he ▸ (h₁.pow 1))
  have hx' : z.1 ≠ 0 := by
    intro h'
    exact h₁.ne_zero (by rw [h',Int.cast_zero])
  have hy' : z.2 ≠ 0 := by
    intro h'
    exact h₂.ne_zero (by rw [h',Int.cast_zero])
  have hp' := hg.trans ((Nat.le_mul_of_pos_left G
    (Nat.mul_pos ((Int.natAbs_pos.mpr hx').trans_le hx)
      ((Int.natAbs_pos.mpr hy').trans_le hy))).trans hv)
  exact (hm p X Y hp' (power_area hk hn hp.pos hv) _ hu _ hw).le.trans
    (upper_power hk hn ha)

end BoxMoments.CubeRatios
