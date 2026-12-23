module

public import BoxMoments.Birational.Generators

/-!
# Restricting the metrized identities to a family of points
-/

@[expose] public section

noncomputable section

namespace BoxMoments

variable {Ω Z J : Type*} {s : ℕ → Ω → ℝ} {h : ℕ → Ω → Prop}
  {f : Ω → J → ℤ} {l r : Ω → Sections.Frame}

namespace Metrics

def Effective.along (M : Effective s) (u : Z → Ω) : Effective (fun p => s p ∘ u) where
  infinity := M.infinity ∘ u
  support := M.support ∘ u
  one z := M.one (u z)
  bad := M.bad
  upper p hp z := M.upper p hp (u z)
  other p hp := (M.other p hp).imp (fun _ h z => h (u z))
  arch := M.arch.imp (fun _ h z => h (u z))
  positive z := M.positive (u z)

theorem Effective.along_height (M : Effective s) (u : Z → Ω) (z : Z) :
    (M.along u).height z = M.height (u z) := rfl

def Frames.along (G : Frames s h f) (u : Z → Ω) {t : ℕ → Z → Prop}
    (ht : ∀ p z, t p z → h p (u z)) : Frames (fun p => s p ∘ u) t (f ∘ u) where
  bad := G.bad
  integral p h hp z hz := G.integral p h hp (u z) (ht p z hz)
  other p hp :=
    let M := G.other p hp
    { X := M.X
      K := M.K
      compact := M.compact
      ratio := M.ratio
      cont := M.cont
      pos := M.pos
      represents z hz := M.represents (u z) (ht p z hz) }
  positive p hp z hz := G.positive p hp (u z) (ht p z hz)

end Metrics

namespace Sections

def Ratio.along {g : Ω → ℝ} (H : Ratio g) (u : Z → Ω) : Ratio (g ∘ u) where
  X := H.X
  topology := H.topology
  K := H.K
  compact := H.compact
  value := H.value
  continuous := H.continuous
  positive := H.positive
  extendsLog z := H.extendsLog (u z)

def Comparison.along (H : Comparison l r) (u : Z → Ω) : Comparison (l ∘ u) (r ∘ u) where
  archimedean := H.archimedean.along u
  bad := H.bad
  ratios p hp := (H.ratios p hp).along u
  good p hp z := H.good p hp (u z)

end Sections

namespace LocalHeights

def Equivalent.along (D : Equivalent l r) (u : Z → Ω) : Equivalent (l ∘ u) (r ∘ u) :=
  ⟨D.scalar ∘ u,fun z => D.unit (u z),D.comparison.along u⟩

def Below.along (D : Below l r) (u : Z → Ω) : Below (l ∘ u) (r ∘ u) :=
  ⟨_,D.remainder.along u,D.relation.along u⟩

end LocalHeights

end BoxMoments
