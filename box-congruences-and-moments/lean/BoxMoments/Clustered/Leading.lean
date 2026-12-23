module

public import BoxMoments.Clustered.Specialization
public import BoxMoments.Poles.Specialize

/-!
# The leading direction in the original pole space

Normalize one scalar coefficient to one and descend its entire
residue block. Any coefficient nonzero after descent was already
nonzero before descent. This is the direction needed for a degree
bound, so no extension of the divisor theory is required.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Clustered

open Scaling

variable {k L J : Type*} [Field k] [Field L] [Fintype J] {D : Scale L}
  {f : k →+* L} {v : L} {u : ℝ} {y : J → L}

theorem reduction (hf : D.Constants f) (hv : D.Exact v u) {a : J → D.ring}
    (ha : ∀ j, (a j:L) = v * y j) (b : J → k[X]) (n : ℕ)
    (h : (linear b hf.reduce (D.red ∘ a)).coeff n ≠ 0) :
    D.Exact ((linear b f y).coeff n) (-u) := by
  have hh : D.red ((linear b hf.lift a).coeff n) ≠ 0 := by
    rw [← coeff_map,linear_map]
    exact h
  have hu := (D.unit_iff _).mp hh
  have he : ((linear b hf.lift a).coeff n : L) = v * (linear b f y).coeff n := by
    change D.ring.subtype _ = _
    rw [← coeff_map,linear_map]
    have h₁ : D.ring.subtype.comp hf.lift = f := rfl
    have h₂ : D.ring.subtype ∘ a = fun j => v*y j := funext ha
    rw [h₁,h₂,linear_scale]
  rw [he] at hu
  have ht := hv.inv.mul hu
  rwa [inv_mul_cancel_left₀ hv.nz,add_zero] at ht

theorem leading [IsAlgClosed k] (hf : D.Constants f)
    (hl : ∀ j, D.high (y j) (-u)) (ht : ∃ j, D.Exact (y j) (-u)) :
    ∃ x : J → k, x ≠ 0 ∧ ∀ b : J → k[X], ∀ n,
      (linear b (RingHom.id _) x).coeff n ≠ 0 → D.Exact ((linear b f y).coeff n) (-u) := by
  obtain ⟨i,hi⟩ := ht
  have hv := hi.inv
  rw [neg_neg] at hv
  let a (j : J) := D.inside (D.lower (D.mul hv.high (hl j)) (show 0 ≤ u + -u by linarith))
  have hai : a i = 1 := Subtype.ext (inv_mul_cancel₀ hi.nz)
  obtain ⟨x,hx⟩ := Poles.descend hf.reduce (D.red ∘ a)
  have hxi : x i = 1 := by
    have hh := hx (MvPolynomial.X i - 1) (by simp [hai])
    simpa [sub_eq_zero] using hh
  refine ⟨x,fun h => one_ne_zero (hxi.symm.trans (congrFun h i)),fun b n he =>
    reduction hf hv (a := a) (fun _ => rfl) b n ?_⟩
  intro hh
  let Q : MvPolynomial J k := ∑ j, MvPolynomial.X j * MvPolynomial.C ((b j).coeff n)
  apply he
  rw [linear_coeff] at hh ⊢
  have hq : MvPolynomial.eval₂Hom hf.reduce (D.red ∘ a) Q = 0 := by
    simpa only [Q,map_sum,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C] using hh
  simpa only [Q,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,RingHom.id_apply]
    using hx Q hq

end BoxMoments.Clustered
