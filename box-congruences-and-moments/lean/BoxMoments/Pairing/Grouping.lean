module

public import BoxMoments.Pairing.Costs
public import BoxMoments.Moments.Four

/-!
# Reduction of the sharp two-list and four-input estimates to local labels

The two applications of the patch theorem are distinct. The first finds
certificates in each large fibre, the second bounds the number of rational
quotients across the entire group.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

open Patch

variable {q B C D A N₀ H K a b h : ℕ} [NeZero q] {γ ε ζ : ℝ} {c d : ZMod q}
  {k : Key} {E : Points} {f : ℤ × ℤ → Entry}

theorem packet_cover (hg : 0 < γ) (he : 0 < ε) (hz : 0 < ζ) (hc : 0 < C)
    (hv : Values D N₀ (γ/2) ε) (ht : Tile c d H K γ) (hs : Costs q B C D A N₀ γ ε)
    (hp : Packet c d H K h D A a b E f k)
    (hl : ∀ p ∈ q.primeFactors, Encoded k (primary (precision q a b k.X k.Y C) p)
      (primary (h * gain q k.X k.Y C) p) B E f) :
    ∃ U : Finset Points, (U.card : ℝ) ≤ (q : ℝ)^ε * (q : ℝ)^ε ∧ E ⊆ U.biUnion id ∧
      ∀ Z ∈ U, Z ⊆ E ∧ Advances q h ((q : ℝ)^(γ/2)) ((q : ℝ)^ζ) Z := by
  let N := precision q a b k.X k.Y C
  let r := h * gain q k.X k.Y C
  have hq := NeZero.pos q
  have hk := hp.good
  have ho := hp.ordered
  have hN : N ∣ q := (precision_dvd _ _ _ _ _ _).trans ho.right
  have hN' := Nat.pos_of_dvd_of_pos hN hq
  have : NeZero N := ⟨hN'.ne'⟩
  have hr : r ∣ q := gain_dvd hp.hd hk.lowX
  have ha := Nat.pos_of_dvd_of_pos ho.left hq
  have h1 := Real.one_le_rpow (Nat.one_le_cast.mpr hq) hz.le
  obtain ⟨hmin,hvol⟩ := reduced_size hq ha hc hk.posX hk.posY hk.bdX hk.bdY hg
    hs.fixed ht.small hk.top ho.order ho.common ho.right
  have hn : N₀ ≤ N := Nat.cast_le.mp (hs.minimum.trans hmin)
  have hgain : h * (q : ℝ)^(γ/2) ≤ (r : ℝ) := by
    unfold r
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (growth hq hc hk.posX hk.posY hk.bdX hk.bdY hs.fixed ht.small) (Nat.cast_nonneg _)
  obtain ⟨l,hsize,hrel⟩ := global_codes hq hN hr hl
  refine cover_split l ((Nat.cast_le.mpr hsize).trans hs.labels) (by positivity) ?_
  intro i _
  have hpair : ∀ z ∈ fibre E l i, ∀ w ∈ fibre E l i, Relation k N r f z w := by
    intro z hz w hw
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    obtain ⟨hw,hv⟩ := mem_filter.mp hw
    exact hrel z hz w hw (hu.trans hv.symm)
  have hcount := count_quotients hv hp (filter_subset (fun z => l z = i) E) hn hvol
    (fun z hz w hw => (hpair z hz w hw).1)
  have hb := Real.rpow_le_rpow (Nat.cast_nonneg N)
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hN)) he.le
  exact by_matching (ratioKey k f) (hcount.trans hb) h1 hr (dvd_mul_right _ _) hgain
    fun z hz w hw => (hpair z hz w hw).2

theorem grouping (h : ∀ d, ChartSupply d) (hc : LocalCodes) : Grouping := by
  intro γ ζ hg _ hz D A
  have he : 0 < ζ/3 := by positivity
  obtain ⟨B,C,hB,hC,hle⟩ := hc D
  obtain ⟨N₀,hv⟩ := uniform_values h D (show 0 < γ/2 by positivity) he
  obtain ⟨M,hM⟩ := costs C D A N₀ hB hg he
  refine ⟨M,?_⟩
  intro q inst hn c d H K ht x y a b ho r s t E st hcert
  obtain ⟨f,hf⟩ := hcert.realize
  have hs := hM q (NeZero.pos _) hn
  have hu : E.image (keyLabel q f) ⊆ Key.grid q D := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact (key_good st hf hz).mem (NeZero.ne _)
  have hh := (Nat.cast_le.mpr (card_le_card hu)).trans hs.keys
  have ht' (k : Key) (hk : k ∈ E.image (keyLabel q f)) :=
    group_packet ht.full ho st hf hk
  have hsplit := cover_split (keyLabel q f) hh (by positivity)
    (fun k hk => packet_cover hg he hz hC hv ht hs (ht' k hk)
      (hle q _ _ _ _ _ _ _ _ _ _ _ (ht' k hk)))
  have heq : (q : ℝ)^(ζ/3) * ((q : ℝ)^(ζ/3) * (q : ℝ)^(ζ/3)) = (q : ℝ)^ζ := by
    have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    rw [← Real.rpow_add hqp,← Real.rpow_add hqp,show ζ/3+(ζ/3+ζ/3) = ζ by ring]
  rw [heq] at hsplit
  exact hsplit

theorem profiles_of_codes (h : ∀ d, ChartSupply d) (hc : LocalCodes) : Profiles :=
  profiles_of_round (one_round (h 2) (grouping h hc))

theorem moments_of_codes (h : ∀ d, ChartSupply d) (hc : LocalCodes)
    (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) : TwoLists :=
  two_lists (profiles_of_codes h hc) hp

end BoxMoments.Pairing
