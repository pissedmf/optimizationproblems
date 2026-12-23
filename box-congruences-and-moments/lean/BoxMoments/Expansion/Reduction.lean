module

public import BoxMoments.Expansion.Shift
public import BoxMoments.Cluster.Roots

/-!
# Reduction of a normalized displacement

Translate only after choosing a center in the residue field.
Taylor coefficients of the normalized polynomial commute with both
the inclusion of the valuation ring and the residue map.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Expansion

open Scaling

variable {L : Type*} [Field L] {D : Scale L} {g : ℝ} {v : L}
  {p : L[X]} {q : Polynomial D.ring}

theorem integral_lift (hv : D.Exact v g) (hp : ∀ n, D.high (p.coeff n) (-g)) :
    ∃ q : Polynomial D.ring, q.map D.ring.subtype = C v * p := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro n
  rw [coeff_C_mul]
  exact ⟨D.inside (D.lower (D.mul hv.high (hp n)) (by linarith)),rfl⟩

theorem read_lift (he : q.map D.ring.subtype = C v * p) (n : ℕ) :
    (q.coeff n : L) = v * p.coeff n := by
  have hh := congrArg (fun r : L[X] => r.coeff n) he
  simp only [coeff_map,coeff_C_mul] at hh
  exact hh

theorem read_reduction (hv : D.Exact v g) (he : q.map D.ring.subtype = C v * p)
    (n : ℕ) : (q.map D.red).coeff n ≠ 0 ↔ D.Exact (p.coeff n) (-g) := by
  rw [coeff_map,D.unit_iff,read_lift he]
  constructor
  · intro h
    have e := hv.inv.mul h
    rwa [inv_mul_cancel_left₀ hv.nz,add_zero] at e
  exact hv.unit

theorem root_of_lift (he : q.map D.ring.subtype = C v * p) {z : D.ring}
    (hz : p.eval (z:L) = 0) : (q.map D.red).IsRoot (D.red z) := by
  have hh : q.eval z = 0 := by
    apply D.ring.subtype_injective
    rw [← eval_map_apply,he,eval_mul,show D.ring.subtype z = (z:L) from rfl,hz,
      mul_zero,map_zero]
  rw [IsRoot.def,eval_map_apply,hh,map_zero]

theorem read_taylor (hv : D.Exact v g) (he : q.map D.ring.subtype = C v * p)
    (z : D.ring) (n : ℕ) :
    (taylor (D.red z) (q.map D.red)).coeff n ≠ 0 ↔
      D.Exact (PowerSeries.coeff n (shift (z:L) p)) (-g) := by
  rw [← map_taylor,coeff_shift]
  apply read_reduction hv
  rw [map_taylor,he,taylor_mul,taylor_C]
  rfl

theorem choose_center {K m : ℕ} (hk : 0 < K) (hm : 0 < m)
    (hb : ∀ n, D.high (p.coeff n) (-g))
    (hd : ∀ n, 2*m < n → ¬ D.Exact (p.coeff n) (-g))
    (ha : ∃ n, D.Exact (p.coeff n) (-g))
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (hr : ∀ i, p.eval (z i : L) = 0) :
    ∃ i, ∃ n ≤ K, D.Exact (PowerSeries.coeff n (shift (z i:L) p)) (-g) := by
  obtain ⟨l,hl⟩ := ha
  have hv := hl.inv
  rw [neg_neg] at hv
  obtain ⟨q,he⟩ := integral_lift hv hb
  have hn : q.map D.red ≠ 0 := by
    intro h
    have ht := (read_reduction hv he l).mpr hl
    rw [h,coeff_zero] at ht
    exact ht rfl
  have hd' : (q.map D.red).natDegree ≤ 2*m := by
    exact natDegree_le_iff_coeff_eq_zero.mpr fun n h =>
      by_contra fun hn => hd n h ((read_reduction hv he n).mp hn)
  obtain ⟨i,_,hi⟩ := Cluster.choose_root hk hm hn hd' hz (fun i => root_of_lift he (hr i))
  obtain ⟨n,hl',h₁⟩ := low_coeff hn hi
  exact ⟨i,n,hl',(read_taylor hv he _ n).mp h₁⟩

end BoxMoments.Expansion
