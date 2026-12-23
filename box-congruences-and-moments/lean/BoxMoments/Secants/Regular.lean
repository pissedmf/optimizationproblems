module

public import BoxMoments.Secants.Retention

/-!
# Passing the two-input restriction through the adelic design

The constant is independent of the two primes, both translations,
the two unit coefficients, the target depth and the subset selected.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing Adelic

variable {q p r H K g j : ℕ} [NeZero q] {c d : ZMod q} {ε C : ℝ}

theorem regular (U : Moduli p r q) (hb : EnergyBound 2 2 ε C)
    {c : Pair → ZMod q} {H : Pair → ℕ} {s : Pair → Finset ℤ}
    {u : Pair → ℤ} {E : Finset Inputs}
    (hc : ∀ i, IsUnit (c i)) (hh : ∀ i, 0 < H i) (hv : ∏ i, H i ≤ q)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) (hE : E ⊆ box s)
    (he : ∀ x ∈ E, Good q (Pairing.depth (Adelic.part c univ x))) (w : Pair → ℤ → ℂ) :
    Triples.profileMass E c w ≤ C * volume H ^ ε * weightMass s w :=
  Triples.design_bound hb (by norm_num) U.large hh hs hE (request q)
    (fun _ hl J => (compare U hc hl J).1) (fun _ hl J => (compare U hc hl J).2)
    (capacity U hh hv) (fun _ hl J x hx => supported U hc hl J x
      (on_units hs x (hE hx)) (he x hx)) w

def vec (x : Pt) : Inputs := ![x.1,x.2]

theorem vec_injective : Function.Injective vec :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

omit [NeZero q] in
theorem part_vec (c d : ZMod q) (x : Pt) :
    Adelic.part ![c,d] univ (vec x) = phase c d x := by
  simp [Adelic.part,Fin.sum_univ_two,vec,phase,target]

omit [NeZero q] in
theorem profile_vec (E : Points) (c d : ZMod q) (w v : ℤ → ℂ) :
    profile (E.image vec) (Adelic.part ![c,d] univ) (tensor ![absolute w,absolute v]) =
      profile E (phase c d) (absolute (pairWeight w v)) := by
  funext u
  rw [profile,fibre,filter_image,sum_image vec_injective.injOn]
  simp only [part_vec]
  simp only [profile,fibre,tensor,Fin.prod_univ_two,vec,Matrix.cons_val_zero,
    Matrix.cons_val_one,pair_absolute]
  rfl

theorem regular_estimate (U : Moduli p r q) (hb : EnergyBound 2 2 ε C) (hC : 0 ≤ C)
    (hc : IsUnit c) (hd : IsUnit d) (hh : 0 < H) (hk : 0 < K) (hv : H*K ≤ q)
    (hg : Good q g) (a b : ℤ) :
    EstimateAt (units q a H) (units q b K) c d g j (√(C * vol₂ H K ^ ε)) := by
  intro s hs t ht _ _ E he w v
  have hE : E.image vec ⊆ box ![s,t] := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hx' := mem_product.mp (mem_filter.mp (he hx)).1
    simpa [Fin.forall_fin_two,vec] using hx'
  have hm : ∀ x ∈ E.image vec, Good q (Pairing.depth (Adelic.part ![c,d] univ x)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [part_vec,show Pairing.depth (phase c d x) = g from (mem_filter.mp (he hx)).2]
    exact hg
  have hw := regular (H := ![H,K]) (u := ![a,b]) U hb
    (by simp [Fin.forall_fin_two,hc,hd] : ∀ i, IsUnit (![c,d] i))
    (by simp [Fin.forall_fin_two,hh,hk]) (by simpa [Fin.prod_univ_two] using hv)
    (by simpa [Fin.forall_fin_two] using And.intro hs ht) hE hm ![absolute w,absolute v]
  rw [Triples.profileMass,profile_vec,pair_weightMass,mass_absolute,mass_absolute,
    show volume ![H,K] = vol₂ H K by simp [volume,vol,sides,vol₂,Fin.prod_univ_two]] at hw
  have h := Real.sqrt_le_sqrt hw
  have h0 : 0 < vol₂ H K := zero_lt_one.trans_le (vol_ge_one hh hk)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (mass_nonneg _ _)] at h
  exact h

end BoxMoments.Secants
