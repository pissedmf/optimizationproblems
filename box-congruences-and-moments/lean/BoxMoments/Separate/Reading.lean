module

public import BoxMoments.Separate.Charge

/-!
# Applying the coordinate costs to actual reciprocal fibres
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Pairing.Local

structure Record {q : ℕ} (c d : ZMod q) (H K a D A : ℕ) where
  z : ℤ × ℤ
  x : IsUnit (z.1 : ZMod q)
  y : IsUnit (z.2 : ZMod q)
  level : depth (phase c d z) = a
  W : Witness c d H K a D A z

namespace Record

variable {q p H K a D A : ℕ} {c d : ZMod q} (R : Record c d H K a D A)

def θ := share R.W.m R.W.n

theorem range : 0 ≤ R.θ ∧ R.θ ≤ 1 := ⟨share_nonneg _ _,share_le R.W.degrees.1 _⟩

theorem charges [NeZero q] (hf : Full c d) (hp : p.Prime) (hq : p ∣ q) :
    charge (ord p q) (ord p (depth c)) (ord p (depth d)) (ord p a) R.θ ≤
      ord p R.W.u.natAbs ∧
    charge (ord p q) (ord p (depth d)) (ord p (depth c)) (ord p a) (1-R.θ) ≤
      ord p R.W.v.natAbs := by
  have _ : Fact p.Prime := ⟨hp⟩
  have ha : 0 < ord p q := (hp.dvd_iff_one_le_factorization (NeZero.ne q)).mp hq
  have hi := (capped_coeff hp c).product hp ((regular_of_unit hp (red_input hq R.y)).pow hp 2)
  have hj := (capped_coeff hp d).product hp ((regular_of_unit hp (red_input hq R.x)).pow hp 2)
  have ht := capped (q := q) hp (num c.val d.val R.z)
  rw [num_depth R.x R.y,R.level] at ht
  have hs := target_unit (c := c) (d := d) hf hp R.x R.y
  rw [R.level] at hs
  have hij := coefficient_budget hf hp hq
  have h : Clears p (ord p q) (c.val*R.z.2^2) (d.val*R.z.1^2) (num c.val d.val R.z) R.W.P R.W.Q :=
    fun i => (ord_dvd p q).trans (residual_dvd R.W R.x R.y i)
  have hf' := Ratio.exact_val hp R.W.nonzero.1
  have hg' := Ratio.exact_val hp R.W.nonzero.2
  constructor
  · exact charge_le ha hi hj ht hs hij h R.W.varies.1 hf'
      (ord_le _ (Int.natCast_dvd.mp (R.W.left _)) (Int.natAbs_pos.mpr R.W.nonzero.1))
  have he : 1-R.θ = share R.W.n R.W.m :=
    sub_eq_of_eq_add' (share_sum R.W.degrees.1 R.W.n).symm
  rw [he]
  exact charge_le ha hj hi ht (by rwa [add_comm (ord p (depth d))]) (by omega)
    h.swap R.W.varies.2 hg'
    (ord_le _ (Int.natCast_dvd.mp (R.W.right _)) (Int.natAbs_pos.mpr R.W.nonzero.2))

end Record

end BoxMoments.Separate
