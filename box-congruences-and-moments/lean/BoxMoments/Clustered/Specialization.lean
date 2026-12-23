module

public import BoxMoments.Clustered.Equations

/-!
# The original contact and witness conditions at an extension point
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Clustered.Table

open Dimension Systems Expansion Scaling

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {u : ι → ℝ}
  (T : Table S p)

theorem detected (hf : D.Constants f) (hp : N*S.A p < S.m p) :
    Detected D K (S.A p) (T.scaled f) (T.read f (f ∘ S.initial)) := by
  obtain ⟨B,hB,d,Q,hq,n,hn,hh⟩ := T.detection hp
  refine ⟨B,hB,d,Q,hq,?_⟩
  have he : (withDen (X ^ S.A p) (Sum.elim T.c T.base) Q).map f =
      withDen (X ^ S.A p) (Sum.elim (T.scaled f) (T.read f (f ∘ S.initial))) Q := by
    change Polynomial.mapRingHom f _ = _
    rw [map_withDen,map_pow,show Polynomial.mapRingHom f X = X from Polynomial.map_X _]
    congr 2
    funext j
    cases j with
    | inl l => rfl
    | inr i => exact T.read_base f i
  dsimp only
  rw [← he]
  constructor
  · intro j
    rw [coeff_map,map_ne_zero_iff _ f.injective]
    exact hf.exact
  exact ⟨n,hn,by rw [coeff_map]; exact (map_ne_zero_iff _ f.injective).mpr hh⟩

theorem contact (hf : D.Constants f) (hx : OnLocus S.locus f ((f ∘ S.initial)+y))
    (hp : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ 1)
    (hm : ∀ e : Λ, Cluster.weight e.val u ≤ 1)
    (hb : ∀ i j, D.high (y ⟨i,j⟩) (-u i)) :
    Contact D (S.A p) (S.m p) u (T.scaled f) (T.read f (f ∘ S.initial)) (T.read f y) := by
  refine ⟨hp,hu,hm,?_,?_,?_,?_⟩
  · intro l n
    rw [scaled,coeff_map]
    exact hf.high _
  · intro i n
    rw [← T.read_base,coeff_map]
    exact hf.high _
  · intro i n
    exact linear_high _ hf (hb i) n
  intro j n hn
  rw [← T.read_add]
  exact T.holds hx j n hn

theorem ceiling [IsAlgClosed L] {ρ : ℝ} (P : Cluster.Precision Λ K ρ N) (hk : 0 < K)
    (hr : 0 < ρ) (ha : N*S.A p < S.m p)
    (hf : D.Constants f) (hx : OnLocus S.locus f ((f ∘ S.initial)+y))
    (hp : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ 1)
    (hm : ∀ e : Λ, Cluster.weight e.val u ≤ 1) (hb : ∀ i j, D.high (y ⟨i,j⟩) (-u i))
    {t : L} (ht : D.Exact t (Cluster.step ρ (S.m p)))
    {z : Fin (Cluster.count K (S.m p)) → k} (hz : Function.Injective z)
    (he : ∀ l, z l ≠ 0) (hv : ∀ l j, (T.read f y j).eval (t*f (z l)) = 0)
    {i : ι} {n d : ℕ} (hl : D.Exact ((T.read f y i).coeff n) (-u i)) (hn : n ≤ S.A p+d) :
    u i ≤ Cluster.eta Λ ρ + Cluster.step ρ (S.m p) * d :=
  Expansion.ceiling P hk hr ha ht (T.contact hf hx hp hu hm hb) (T.detected hf ha)
    (z := hf.lift ∘ z) (hf.reduce.injective.comp hz) (fun l => hf.exact (he l)) hv hl hn

end BoxMoments.Clustered.Table
