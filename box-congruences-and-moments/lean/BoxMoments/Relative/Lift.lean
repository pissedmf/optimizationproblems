module

public import BoxMoments.Relative.Diagonal

/-!
# Building the arithmetic lift on the resolved family

Use one inverse polynomial list for all generic conditions. The input
constant at a bad place is uniform in the integral point and in the
auxiliary prime. No height inequality enters the construction.
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter

namespace BoxMoments.Relative

open Geometry Asymptotic LocalHeights Support

variable {ι κ L I : Type*} [Fintype ι] [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L} {G : Chart D r T}
    {pairs : FixedPair → Prop}

structure Resolution (pairs : FixedPair → Prop) (G : Chart D r T) where
  allowed : pairs G.Y
  B : Polarized G
  embed : Birational.Embedding G.B B.metricA
  boundary : Birational.Spread G.B G.coord
  F : Blowup B

namespace Resolution

variable (R : Resolution pairs G)

def inverse : Inverse D.E.P r ι κ :=
  ⟨R.embed.m,1,one_pos,(G.M.A.inverse G.B R.embed.b R.embed.generate).choose⟩

variable {O : G.Y.datum.Point → Prop}

theorem read_inverse (A : G.Lifts O) (z : Site A.Q) :
    (∃ j, R.inverse.value z.i z.x z.c j ≠ 0) ∧
      Height.logHeight (fun j => G.B.read (A.u z) (R.embed.b j)) =
        R.inverse.height z.i z.x z.c :=
  (G.M.A.inverse G.B R.embed.b R.embed.generate).choose_spec (A.u z) _ (A.coordinates z)

def ample (A : G.Lifts O) :
    Equivalent (fun z => (R.inverse.power:ℝ) • R.B.metricA (G.B.point (A.u z)))
      (fun z => primitive (R.inverse.height z.i z.x z.c)) := by
  have h := R.embed.compare.along A.u
  have he := funext fun z => (R.read_inverse A z).2
  change Equivalent _ (primitive ∘ fun z => Height.logHeight
    (fun j => G.B.read (A.u z) (R.embed.b j))) at h
  rw [he] at h
  have eq : (R.inverse.power:ℝ) = 1 := Nat.cast_one
  rw [eq]
  simp only [one_smul]
  exact h

def exceptional (A : G.Lifts O) (hr : 3 ≤ r) : Exceptional A.Q := by
  have : Nonempty ι := ⟨V.varying.choose⟩
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  exact ⟨_,R.F.E.effective.along (G.specialize A),
    R.F.ideal.frames.along (G.specialize A) (G.good_at A)⟩

def lift [Finite I] (H : System R.B I) (A : G.Lifts O) (hr : 3 ≤ r) :
    LocalHeights.Lift V T R.inverse (H.model R.allowed) O where
  chart := A.Q
  point z := G.B.point (A.u z)
  inside := A.inside
  nonzero z := (R.read_inverse A z).1
  ample := R.ample A
  boundary := R.boundary.boundary A.u (fun z a => z.x a.1 a.2)
    (fun z => G.reads (G.specialize A z))
  exceptional := R.exceptional A hr
  dim := D.d
  positive := D.positive
  before := R.F.before ∘ G.specialize A
  after := R.F.after ∘ G.specialize A
  canonical z := R.F.reads _
  discrepancy := (R.F.discrepancy (by omega)).along (G.specialize A)

end Resolution

end BoxMoments.Relative
