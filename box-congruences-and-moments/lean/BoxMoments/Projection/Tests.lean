module

public import BoxMoments.Projection.Fibre
public import BoxMoments.Patches.Product

/-!
# Projecting all three edge equations together
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Patch

namespace System

variable (J : System) {v : Triple} (D : Basis v) {E : Points}

structure On (E : Points) : Prop where
  a : ∀ x ∈ E, J.a.Solves (one x) (two x)
  b : ∀ x ∈ E, J.b.Solves (two x) (three x)
  c : ∀ x ∈ E, J.c.Solves (three x) (one x)

def tests (g : ℕ) : TestList :=
  [(D.equation first J.a,rest J.m g),(D.equation second J.b,rest J.n g),
    (D.equation third J.c,rest J.l g)]

variable {J} {g : ℕ}

theorem On.batch (h : J.On E) (hp : J.Period (scale g v)) :
    Batch (J.projected g) 3 (E.image D.project) (J.tests D g) := by
  exact triple (le_refl 3) (rest_pos J.hm _) (rest_pos J.hn _) (rest_pos J.hl _)
    ((J.mn.of_dvd_left (rest_dvd _ _)).of_dvd_right (rest_dvd _ _))
    ((J.ml.of_dvd_left (rest_dvd _ _)).of_dvd_right (rest_dvd _ _))
    ((J.nl.of_dvd_left (rest_dvd _ _)).of_dvd_right (rest_dvd _ _))
    (D.test first J.a (rest_dvd _ _) (remove J.hm hp.first) h.a)
    (D.test second J.b (rest_dvd _ _) (remove J.hn hp.second) h.b)
    (D.test third J.c (rest_dvd _ _) (remove J.hl hp.third) h.c)

end System

namespace Size

variable {v : Triple} {E : Points} {S : Size}

theorem image (D : Basis v) (h : Box E S.X S.Y S.Z) :
    Spread (E.image D.project) Prod.fst (S.width D.a) ∧
    Spread (E.image D.project) Prod.snd (S.width D.b) := by
  obtain ⟨ha,hb⟩ := S.widths_pos D
  constructor <;> intro u hu w hw <;>
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu <;>
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  · exact S.spread h D.a ha x hx y hy
  exact S.spread h D.b hb x hx y hy

end Size

end BoxMoments.Projection
