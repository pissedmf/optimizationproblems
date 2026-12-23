module

public import BoxMoments.Positivity.Products
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.Positivity

/-!
# Textbook positivity data

On the base the numerical divisor space is `V d`, while the dimension
of the variety is `p+1`. The rank of each modification is allowed to
vary. A general complete intersection of a sufficiently divisible
multiple of the rational ample approximant gives the single curve in
`covering`. Its degree functional is rescaled by a positive number.

The form of the algebraic Morse inequality used below combines it
with monotonicity under pseudo-effective addition and birational
invariance of the volume. All three concern arbitrary classes.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity

abbrev Test (d : ℕ) := V d →L[ℝ] ℝ

/-- One birational model and a rational ample approximant on it. -/
structure Model {d : ℕ} (p : ℕ) (nef : Set (V d)) (top vol : V d → ℝ)
    (covering : Set (Test d)) (G : V d) where
  e : ℕ
  D : Products e
  pull : V d →ₗ[ℝ] V e
  lift : ∀ {x}, x ∈ nef → pull x ∈ D.nef
  projection : ∀ x, D.pow (p+1) (pull x) [] = top x
  M : V e
  positive : M ∈ D.nef
  small : pull G - M ∈ D.psef
  c : Test d
  member : c ∈ covering
  r : ℝ
  scale : 0 < r
  read : ∀ x, D.pow p M [pull x] = r * c x
  morse : ∀ {x y}, x ∈ D.nef → y ∈ D.nef → ∀ z, pull z - (x-y) ∈ D.psef →
    D.pow (p+1) x [] - ((p:ℝ)+1) * D.pow p x [y] ≤ vol z

variable {d : ℕ} {E : Set (V d)} {C : Set (Test d)}

def Model.mass {p : ℕ} {nef : Set (V d)} {top vol : V d → ℝ} {G : V d}
    (m : Model p nef top vol C G) := m.D.pow (p+1) m.M []

/-- No dual cone, density, list of classes or movable comparison is
assumed. The last field is Fujita approximation in numerical form. -/
structure Data (E : Set (V d)) (C : Set (Test d)) where
  p : ℕ
  A : V d
  nef : Set (V d)
  ample : A ∈ nef
  dominates : ∀ X, ∃ b : ℝ, ∀ t ≥ b, t • A - X ∈ nef
  top : V d → ℝ
  vol : V d → ℝ
  continuous : Continuous vol
  big : ∀ G, 0 < vol G → G ∈ E
  absorbs : ∀ D, ∃ t : ℝ, 0 ≤ t ∧ 0 < vol (D+t • A)
  fujita : ∀ G, 0 < vol G → ∀ δ : ℝ, 0 < δ →
    ∃ m : Model p nef top vol C G, vol G - δ < m.mass

namespace Data

variable (P : Data E C)

abbrev Chart (G : V d) := Model P.p P.nef P.top P.vol C G

/-- A common sufficiently positive twist for three prescribed classes. -/
theorem twist (G X : V d) :
    ∃ H ∈ P.nef, H-G ∈ P.nef ∧ H+X ∈ P.nef ∧ H-X ∈ P.nef := by
  obtain ⟨a,ha⟩ := P.dominates 0
  obtain ⟨b,hb⟩ := P.dominates G
  obtain ⟨c,hc⟩ := P.dominates (-X)
  obtain ⟨e,he⟩ := P.dominates X
  let t := max (max a b) (max c e)
  have h₁ : max a b ≤ t := le_max_left _ _
  have h₂ : max c e ≤ t := le_max_right _ _
  refine ⟨t • P.A,?_,hb _ ((le_max_right _ _).trans h₁),?_,he _ ((le_max_right _ _).trans h₂)⟩
  · simpa using ha _ ((le_max_left _ _).trans h₁)
  · simpa [sub_neg_eq_add] using hc _ ((le_max_left _ _).trans h₂)

variable {G X H : V d}

theorem scaled (m : P.Chart G) (x y : V m.e) (s : ℝ) :
    m.D.pow P.p y [s • x] = s * m.D.pow P.p y [x] := by
  have e (u : V m.e) : m.D.pow P.p y [u] =
      m.D.deg (u :: (List.replicate P.p y ++ [])) := m.D.symm List.perm_middle
  rw [e, e]
  simpa using m.D.linear s 0 x x (List.replicate P.p y)

/-- Moving backwards along the ample class bounds the mass of any approximant. -/
theorem backwards (m : P.Chart G) {h : ℝ} (hh : 0 ≤ h)
    (hz : P.vol (G-h • P.A) ≤ 0) :
    m.mass ≤ ((P.p:ℝ)+1) * (h * (m.r * m.c P.A)) := by
  have hr := m.morse m.positive (m.D.scale hh (m.lift P.ample)) (G-h • P.A)
    (by rw [map_sub,map_smul,sub_sub_sub_cancel_right]; exact m.small)
  rw [P.scaled, m.read] at hr
  exact sub_nonpos.mp (hr.trans hz)

end Data
end BoxMoments.Positivity
