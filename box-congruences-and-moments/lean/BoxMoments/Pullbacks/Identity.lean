module

public import BoxMoments.Pullbacks.Family
public import BoxMoments.MapSpaces.ExactMaps
public import BoxMoments.Relative.Identity

/-!
# The exact comparison from the original relative equations

The open condition here is the nonvanishing of the integral test
already present in the prepared chart. Its path rigidity is a theorem
over every residue field. The unrestricted chart respects the original
equations simply by composition with the universal map.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks.Identity

open Geometry Asymptotic Relative Sections PathGeometry

variable {ι : Type*} [Fintype ι] {r K : ℕ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (empty ι)} {pairs : FixedPair → Prop}
    {R : Resolution pairs G} {C : Coordinates R.B} {c : Dual R.B.dim}

structure Curve (R : Resolution pairs G) (C : Coordinates R.B) (c : Dual R.B.dim) where
  W : Spread R C c
  active : ∀ j, MapSpaces.Exact.test (W.U.z ∘ Sum.inl) (W.U.x j) D.w ≠ 0
  maps : ∀ n, MapSpaces.Universal (W.selection n)
  equations : ∀ n, MapSpaces.Exact.Equations (maps n) Sum.inl D.E.equation

namespace Curve

variable (Y : Curve R C c)

abbrev base := MapSpaces.Exact.base Y.W.U

theorem cost :
    c (∑ j, ∑ i, R.B.classes (C.H j i)) = ∑ j, (Y.base.heights j:ℝ) := by
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_sum,Deformations.IdentityBase.heights,Nat.cast_sum]
  exact sum_congr rfl (fun i _ => Y.W.coordinate j i)

theorem degree (K : ℕ) :
    (Relative.Identity.list R C K).classes.degrees c none = Y.base.degree K := by
  change c (C.initial R.F + ((Fintype.card ι:ℝ)/K) • (∑ j, ∑ i, R.B.classes (C.H j i))) = _
  rw [map_add,Y.W.initial,map_smul,smul_eq_mul,Y.cost]
  rfl

theorem lifted (h : D.avoids K) (n : ℕ) :
    Nonempty (Y.base.Amplified K (Y.base.S.p^(Y.base.S.b*n))) :=
  MapSpaces.Exact.realize (Y.maps n) (w := D.w)
    ⟨Y.active,fun b x => D.rigid h b x⟩ (Y.equations n)

end Curve

def Curves (R : Resolution pairs G) (C : Coordinates R.B) :=
  ∀ c ∈ R.B.covering, Nonempty (Curve R C c)

theorem reductions (h : D.avoids K) (g : Curves R C) :
    Deformations.ExactReductions ι K r (Relative.Identity.list R C K).classes.numerical := by
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨Y⟩ := g c hc
  exact ⟨Y.base,Y.degree K,Y.lifted h⟩

end BoxMoments.Pullbacks.Identity
