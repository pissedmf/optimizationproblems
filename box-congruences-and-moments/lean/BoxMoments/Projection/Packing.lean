module

public import BoxMoments.Projection.Size

/-!
# The first minimum by an integer packing argument

If distinct points with equal records have radius at least R, a
rectangular grid with sides rounded upwards embeds into the record set.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods

namespace Size

def side (R a : ℕ) := (R-1)/a + 1

variable {R a : ℕ}

theorem cover (ha : 0 < a) : R ≤ side R a * a := by
  have h := Nat.div_add_mod (R-1) a
  have hh := Nat.mod_lt (R-1) ha
  rw [side,add_mul,one_mul,mul_comm ((R-1)/a)]
  omega

theorem near (hr : 0 < R) (i j : Fin (side R a)) :
    ((i.val:ℤ) - j.val).natAbs * a < R := by
  have hi := i.isLt
  have hj := j.isLt
  unfold side at hi hj
  have he : ((i.val:ℤ) - j.val).natAbs ≤ (R-1)/a := by omega
  exact (Nat.mul_le_mul_right a he).trans_lt ((Nat.div_mul_le_self _ _).trans_lt (by omega))

variable (S : Size)

abbrev Grid (R : ℕ) := Fin (side R (S.Y*S.Z)) × Fin (side R (S.X*S.Z)) ×
  Fin (side R (S.X*S.Y))

def point (z : S.Grid R) : Triple := (z.1.val,z.2.1.val,z.2.2.val)

theorem packing {α : Type} [Fintype α] (χ : Triple → α) (hr : 0 < R)
    (h : ∀ x y, χ x = χ y → x-y ≠ 0 → R ≤ S.radius (x-y)) :
    R^3 ≤ Fintype.card α * S.volume^2 := by
  have inj : Function.Injective (fun z : S.Grid R => χ (S.point z)) := by
    intro i j he
    have ht : S.radius (S.point i - S.point j) < R :=
      max_lt (near hr _ _) (max_lt (near hr _ _) (near hr _ _))
    have hu := sub_eq_zero.mp (by_contra fun ne => (h _ _ he ne).not_gt ht)
    simp [point] at hu
    exact Prod.ext (Fin.ext hu.1) (Prod.ext (Fin.ext hu.2.1) (Fin.ext hu.2.2))
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Grid,Fintype.card_prod,Fintype.card_fin] at hc
  have h₁ := cover (R := R) (Nat.mul_pos S.hy S.hz)
  have h₂ := cover (R := R) (Nat.mul_pos S.hx S.hz)
  have h₃ := cover (R := R) (Nat.mul_pos S.hx S.hy)
  rw [pow_succ,pow_two]
  apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans
  apply le_trans _ (Nat.mul_le_mul_right (S.volume^2) hc)
  unfold volume
  exact le_of_eq (by ring)

end Size

end BoxMoments.Projection
