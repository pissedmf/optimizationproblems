module

public import BoxMoments.Positivity.Model

/-!
# A uniform lower estimate for the volume along a segment

Write the endpoint as the difference `(H+X)-H` of nef classes.
All mixed errors are bounded with the top intersection of `H+H` on
the base. In particular the bound is fixed before applying Fujita
approximation. The first-order terms involving `H` cancel.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity.Data

variable {d : ℕ} {E : Set (V d)} {C : Set (Test d)} (P : Data E C)
    {G X H : V d}

theorem bound (m : P.Chart G)
    (hH : H ∈ P.nef) (hG : H-G ∈ P.nef) (hL : H+X ∈ P.nef) (hX : H-X ∈ P.nef) :
    m.pull (H+H) ∈ m.D.nef ∧ m.D.Below (m.pull (H+H)) m.M ∧
    m.D.Below (m.pull (H+H)) (m.pull (H+X)) ∧
    m.D.Below (m.pull (H+H)) (m.pull H) := by
  have h := m.lift hH
  refine ⟨by rw [map_add]; exact m.D.add h h, ⟨m.positive,?_⟩, ⟨m.lift hL,?_⟩, h, ?_⟩
  · have e := m.D.addE (m.D.included (m.D.add h (m.lift hG))) m.small
    rw [map_sub] at e
    rw [map_add]
    convert e using 1
    abel
  · rw [← map_sub, add_sub_add_left_eq_sub]
    exact m.D.included (m.lift hX)
  · rw [map_add,add_sub_cancel_right]
    exact m.D.included h

theorem forward (m : P.Chart G)
    (hH : H ∈ P.nef) (hG : H-G ∈ P.nef) (hL : H+X ∈ P.nef) (hX : H-X ∈ P.nef)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)^(P.p+1) * m.mass + ((P.p:ℝ)+1) * s *
      ((1-s)^P.p * (m.r * m.c X) - P.p * s * P.top (H+H)) ≤
        P.vol ((1-s) • G + s • X) := by
  let T := (1-s) • m.M + s • m.pull (H+X)
  have hp := sub_nonneg.mpr ht
  have ht' : T ∈ m.D.nef := m.D.add (m.D.scale hp m.positive) (m.D.scale hs (m.lift hL))
  have h := m.morse ht' (m.D.scale hs (m.lift hH)) ((1-s) • G + s • X) (by
    have e : m.pull ((1-s) • G + s • X) - (T - s • m.pull H) =
        (1-s) • (m.pull G - m.M) := by
      simp only [T,map_add,map_smul,smul_add,smul_sub]
      abel
    rw [e]
    exact m.D.scaleE hp m.small)
  rw [P.scaled] at h
  obtain ⟨hu,hm,hl,hh⟩ := P.bound m hH hG hL hX
  have a := m.D.lower P.p hs ht m.positive (m.lift hL) (l := []) (by simp)
  have b := m.D.error P.p hs ht hu hm hl (l := [m.pull H]) (by simpa using hh)
  rw [m.read, map_add m.c] at a
  rw [List.length_singleton, m.projection, m.read] at b
  refine le_trans ?_ h
  unfold Model.mass
  unfold T
  linear_combination a + ((P.p:ℝ)+1) * s * b

end BoxMoments.Positivity.Data
