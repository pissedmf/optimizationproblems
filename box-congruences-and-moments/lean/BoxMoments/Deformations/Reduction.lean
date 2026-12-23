module

public import BoxMoments.Deformations.Orders
public import BoxMoments.Deformations.Partial
public import BoxMoments.Sections.Cone

/-!
# Amplifying one reduced covering curve

The numerical identifications refer to the original curve only. At
each power we supply a chart of maps, the tangent data and the regular
coordinate evaluations. We derive all the amplified numerical data
and the unbounded sequence of degrees.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Deformations

open Dimension Geometry Poles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r : ℕ}

structure Source where
  k : Type
  F : Type
  α : Type
  [scalars : Field k]
  [closed : IsAlgClosed k]
  [functions : Field F]
  [extension : Algebra k F]
  p : ℕ
  prime : p.Prime
  [characteristic : ExpChar F p]
  b : ℕ
  positive : 0 < b

attribute [instance] Source.scalars Source.closed Source.functions Source.extension
  Source.characteristic

structure Base (d : ι → ℕ) (r : ℕ) where
  S : Source
  profile : Profile
  f : ℕ
  site : Fin r → Problem S.k S.F S.α d
  common : ∀ j, ∑ p, (site j).m p = f

namespace Base

variable (B : Base d r)

def classes : Option (Blocks ι r) → ℝ
  | none => B.profile.degree + B.f
  | some (j,J) => ((B.site j).data.cost d J.val:ℝ) - (B.site j).data.degree J.val

structure Amplified (B : Base d r) (e : ℕ) where
  chart : Chart B.S.k B.profile e (e*B.f)
  tangent : Tangent chart
  site : Fin r → Problem B.S.k B.S.F B.S.α d
  pull : ∀ j, Power (B.site j) (site j) e
  recovery : Recovery chart.family (fun j => pack '' (site j).solutions)
    (fun j => pack (site j).initial)

variable {B} {n : ℕ}

def Amplified.partialData (D : B.Amplified (B.S.p^n)) :
    Partial B.S.k B.S.F B.S.α B.profile d r (B.S.p^n) B.f B.classes where
  chart := D.chart
  tangent := D.tangent
  site := D.site
  common j := by rw [(D.pull j).total,B.common]
  recovery := D.recovery
  degrees j J := ((D.pull j).class_eq B.S.prime J.val).symm

end Base

def Reductions (d : ι → ℕ) (r : ℕ) (N : Sections.Classes (Option (Blocks ι r))) :=
  ∀ c ∈ N.covering, ∃ B : Base d r, N.degrees c = B.classes ∧
    ∀ t : ℕ, Nonempty (B.Amplified (B.S.p^(B.S.b*t)))

theorem moving {N : Sections.Classes (Option (Blocks ι r))} (h : Reductions d r N) :
    Geometry.Moving d r N.numerical := by
  rintro a ⟨c,hc,rfl⟩
  obtain ⟨B,hB,hf⟩ := h c hc
  rw [hB]
  refine ⟨B.profile.constant,powers B.S.prime B.S.positive (fun t => ?_)⟩
  obtain ⟨A⟩ := hf t
  exact ⟨A.partialData.deformation rfl⟩

theorem comparison {N : Sections.Classes (Option (Blocks ι r))} (h : Reductions d r N) :
    ∃ (s : Finset (Option (Blocks ι r))) (w : Option (Blocks ι r) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • N.list i) ∈ Sections.cone N.effective :=
  (moving h).comparison

end BoxMoments.Deformations
