module

public import BoxMoments.Poles.Place

/-!
# Finite-order neighborhoods of a rational point

Unlike a contact constraint of length zero, order at least zero
means regularity. We use the underlying additive valuation at zero.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Poles.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (P : Place k F) {n m : ℕ} {x y : F}

def atLeast (n : ℕ) (x : F) := ((n:ℤ) : WithTop ℤ) ≤ P.v x

theorem atLeast_iff : P.atLeast n x ↔ x = 0 ∨ (n:ℤ) ≤ P.ord x := by
  unfold atLeast
  by_cases hx : x = 0
  · simp [hx,P.v.map_zero]
  rw [← P.coe hx,WithTop.coe_le_coe]
  simp [hx]

theorem atLeast_zero (n : ℕ) : P.atLeast n 0 := P.atLeast_iff.mpr (.inl rfl)

theorem atLeast_const (a : k) : P.atLeast 0 (algebraMap k F a) := by
  by_cases h : a = 0
  · rw [h,map_zero]; exact P.atLeast_zero 0
  unfold atLeast
  simp [P.trivial _ h]

theorem atLeast_one : P.atLeast 0 1 := by simpa using P.atLeast_const 1

theorem const_zero {a : k} (ha : P.atLeast 1 (algebraMap k F a)) : a = 0 := by
  by_contra h
  unfold atLeast at ha
  rw [P.trivial a h] at ha
  rw [← WithTop.coe_zero] at ha
  have := WithTop.coe_le_coe.mp ha
  omega

variable {P}

theorem atLeast.lower (h : P.atLeast n x) (hm : m ≤ n) : P.atLeast m x :=
  le_trans (WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr hm)) h

theorem atLeast.regular (h : P.atLeast n x) : P.atLeast 0 x := h.lower (Nat.zero_le _)

theorem atLeast.add (hx : P.atLeast n x) (hy : P.atLeast n y) : P.atLeast n (x+y) :=
  P.v.map_le_add hx hy

theorem atLeast.sub (hx : P.atLeast n x) (hy : P.atLeast n y) : P.atLeast n (x-y) := by
  rw [sub_eq_add_neg]
  refine hx.add ?_
  rwa [atLeast,P.v.map_neg]

theorem atLeast.mul (hx : P.atLeast n x) (hy : P.atLeast m y) : P.atLeast (n+m) (x*y) := by
  unfold atLeast
  rw [Int.natCast_add,WithTop.coe_add,P.v.map_mul]
  exact add_le_add hx hy

theorem atLeast.mul_left (hx : P.atLeast 0 x) (hy : P.atLeast n y) : P.atLeast n (x*y) := by
  simpa only [zero_add] using hx.mul hy

theorem atLeast.mul_right (hx : P.atLeast n x) (hy : P.atLeast 0 y) : P.atLeast n (x*y) := by
  simpa only [add_zero] using hx.mul hy

theorem atLeast.of_mem (hm : 0 < m) (hx : x ∈ P.vanish m) : P.atLeast m x :=
  (P.mem.mp hx).resolve_left hm.ne' |> P.atLeast_iff.mpr

/-- A uniformizer, with the residue field identified with the constants. -/
structure Parameter (P : Place k F) where
  t : F
  nz : t ≠ 0
  order : P.ord t = 1
  residue : ∀ x : F, P.atLeast 0 x → ∃ a : k, P.atLeast 1 (x-algebraMap k F a)

namespace Parameter

variable (T : P.Parameter)

theorem high : P.atLeast 1 T.t := P.atLeast_iff.mpr (.inr (by rw [T.order]; simp))

theorem power (n : ℕ) : P.ord (T.t^n) = n := by rw [P.pow T.nz,T.order,mul_one]

theorem shift (hf : P.atLeast (n+m) (T.t^n*x)) : P.atLeast m x := by
  by_cases hx : x = 0
  · rw [hx]; exact P.atLeast_zero _
  rw [P.atLeast_iff,P.mul (pow_ne_zero _ T.nz) hx] at hf
  have h := hf.resolve_left (mul_ne_zero (pow_ne_zero _ T.nz) hx)
  rw [T.power] at h
  exact P.atLeast_iff.mpr (.inr (by omega))

theorem regularize {a : ℕ} (h : -(a:ℤ) ≤ P.ord x) : P.atLeast 0 (T.t^a*x) := by
  by_cases hx : x = 0
  · rw [hx,mul_zero]; exact P.atLeast_zero _
  rw [P.atLeast_iff,P.mul (pow_ne_zero _ T.nz) hx,T.power]
  omega

end Parameter

end BoxMoments.Poles.Place
