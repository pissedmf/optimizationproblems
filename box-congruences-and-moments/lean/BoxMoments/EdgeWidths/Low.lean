module

public import BoxMoments.EdgeWidths.Level

/-!
# Every costly collision on a strict tile at levels three and four
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts RationalData

variable {N : Powers} {D : Layout} {H : Index → ℕ} {G k q : ℕ} [NeZero q]
  {c : Index → ZMod q} {s : Index → Finset ℤ} {z : Index → ℤ} {K : ℝ} {F : Finset Copies}

def first {a : ℕ} (h : a = 3 ∨ a = 4) : Mark a := ⟨1,by decide,by omega⟩

theorem residual (p : ℕ) {a : ℕ} (h : a = 3 ∨ a = 4) :
    ∃ u, p^(a-1) = p*u ∧ p^a = p^2*u ∧ (u = p ∨ u = p^2) ∧ (a = 3 → u = p) := by
  rcases h with rfl|rfl
  · exact ⟨p,by norm_num; ring,by ring,Or.inl rfl,fun _ => rfl⟩
  exact ⟨p^2,by norm_num; ring,by ring,Or.inr rfl,by omega⟩

theorem low (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Band N) (hc : Chosen D N H)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hu : Uniform c s) (he : F ⊆ equalPairs (box s) (part c univ))
    (hf : ∀ e ∈ F, Costly c e) (V : Index → ℤ → ℂ) :
    cross F (tensor V) (tensor V) ≤ 4 * (K^2 * weightMass s V) := by
  rcases F.eq_empty_or_nonempty with rfl|⟨b,hb'⟩
  · rw [cross,sum_empty]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (weightMass_nonneg _ _))
  have ht (e : Copies) (hx : e ∈ F) : N.Odd ∧ ∃ t, Selected N D c e 1 1 1 t := by
    have hp : Collision s c e := ⟨hu,on_units hs,he hx⟩
    unfold Band at hb
    exact hp.costly (hf e hx) hm hq (by omega) (by omega) (by omega)
  have ho := (ht b hb').1
  let u := first hb.1
  let v := first hb.2.1
  let w := first hb.2.2
  refine transfer hm hq ho u v w hh hn hs h he (fun e hx => (ht e hx).2) ?_ V
  intro t
  let g := (hm.signed t).grid hq ho u v w
  have hw : ∀ J, size H J ≤ modulus (signed (sign t) c) J := by rwa [signed_modulus]
  have hc' := capacity (hm.signed t) hq ho u v w hw
  rw [hq,Powers.Q,Powers.M,Powers.L,Powers.R] at hv
  rcases hc with ⟨ha,hl,hr,hs',hr'⟩|⟨ha,hor⟩
  · have hg : g.Cubic := by
      refine ⟨hr',hs',pow_one _,pow_one _,pow_one _,?_,?_,?_⟩
      · change N.p^(N.a-1) = N.p^2
        rw [ha]
      · change N.s^(N.b-1) = N.s^2
        rw [hl]
      change N.r^(N.d-1) = N.r^2
      rw [hr]
    rw [ha,hl,hr] at hv
    exact ⟨g.Cancelled,cube_tile hg hc' hh.pos hv,fun _ _ h' =>
      h'.cancelled hm hq u.pos rfl rfl rfl⟩
  obtain ⟨a,hl,hl',ha',hla⟩ := residual N.s hb.2.1
  obtain ⟨b,hr,hr',hb'',hrb⟩ := residual N.r hb.2.2
  have hg : g.Fourth a b := by
    refine ⟨pow_one _,pow_one _,pow_one _,?_,hl,hr,ha',hb''⟩
    change N.p^(N.a-1) = N.p^3
    rw [ha]
  rw [ha,hl',hr'] at hv
  refine ⟨g.Shallow,fourth_tile hg hc' hh.pos hv ?_,fun _ _ h' =>
    h'.shallow hm hq (by omega) rfl rfl rfl⟩
  exact hor.imp id (fun h' => h'.imp (fun hx => ⟨hrb hx.1,hx.2⟩) (fun hy => ⟨hla hy.1,hy.2⟩))

end BoxMoments.EdgeWidths
