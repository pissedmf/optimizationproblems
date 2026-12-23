module

public import BoxMoments.Periods.Gradient

/-!
# Combining the tests on a large part of the lift

The singular central equation remains among the requested
identities even when its derivative supplies the smooth test.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods.Frame.System.Chart

open Patch

variable {S : Frame} {J : System S} {D : Axes} {P Q : ℤ[X]} {d : ℕ}
  (H : Chart J D P Q) {U : SiteSet}

def valid (z : ℤ × ℤ) := ∀ t ∈ H.probes, satisfies t.2 t.1 z

theorem above (ha : D.a ≠ 0) {x y w u : ℤ} (he : D.project (x,y,w) = param P Q u)
    (h : J.Solves x y w) : H.valid (u,x) := by
  have hu : D.across x y = eval u P := congrArg Prod.fst he
  have hw : w = eval u Q := congrArg Prod.snd he
  have ht := H.lift_iff (evalRingHom u) (D.along x y) ha
  have ev (T : ℤ[X]) : evalRingHom u T = eval u T := rfl
  simp only [ev,← hu,← hw,Axes.left,Axes.right,Pass,eval_X] at ht
  exact fun t ht' => satisfies_iff.mpr (ht.mp h t ht')

def uniform (U : SiteSet) :=
  (∀ z ∈ U, ¬satisfies S.F (H.centerSlice.gradient (base D P)) z) ∨
  ∀ z ∈ U, satisfies S.F (H.centerSlice.gradient (base D P)) z

theorem half (U : SiteSet) :
    ∃ V ⊆ U, U.card ≤ 2*V.card ∧ H.uniform V := by
  classical
  let R := satisfies S.F (H.centerSlice.gradient (base D P))
  have he := card_filter_add_card_filter_not (s := U) R
  by_cases h : U.card ≤ 2*(U.filter R).card
  · exact ⟨_,filter_subset R U,h,Or.inr fun _ hz => (mem_filter.mp hz).2⟩
  exact ⟨_,filter_subset (fun z => ¬R z) U,by omega,Or.inl fun _ hz => (mem_filter.mp hz).2⟩

theorem batch (ha : D.a ≠ 0) (hd : 1 ≤ d) (hp : P.natDegree ≤ d)
    (hq : Q.natDegree ≤ d) (hv : ∀ z ∈ U, H.valid z) (hu : H.uniform U) :
    Batch (D.a.natAbs*S.scale D.a D.b) (4+2*d) U H.probes := by
  obtain ⟨h₀,h₁,hg,h₂,h₃⟩ := H.bounds hd hp hq
  simp only [valid,probes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at hv
  have hm : 0 < S.main D.a D.b :=
    Nat.mul_pos (rest_pos S.ht _) S.hf
  refine ⟨?_,show 4 ≤ 4+2*d by omega,?_⟩
  · intro p h
    have hpr := Nat.prime_of_mem_primeFactors h
    have hh := component (Int.natAbs_pos.mpr ha) hm (rest_pos S.hl D.a) (rest_pos S.hr D.b)
      ((S.cl.of_dvd_left (S.main_dvd _ _)).of_dvd_right (rest_dvd _ _))
      ((S.cr.of_dvd_left (S.main_dvd _ _)).of_dvd_right (rest_dvd _ _))
      ((S.lr.of_dvd_left (rest_dvd _ _)).of_dvd_right (rest_dvd _ _))
      hpr (Nat.dvd_of_mem_primeFactors h)
    rcases hh with ⟨hi,hs⟩|⟨hi,hs⟩|⟨hi,hs⟩|⟨_,hs⟩
    · obtain rfl := J.only hpr (hi.trans (S.main_dvd _ _))
      by_cases he : S.F ∣ rest S.T (S.middle D.a D.b)
      · exact ⟨_,h₁.trans (by omega),fun z hz =>
          ⟨satisfies_of_dvd hs (hv z hz).2.1,H.early he z⟩⟩
      rcases hu with hu | hu
      · exact ⟨_,h₁.trans (by omega),fun z hz =>
          ⟨satisfies_of_dvd hs (hv z hz).2.1,H.centerSlice.regular _ _ (hu z hz)⟩⟩
      obtain ⟨heq,hnd,hq'⟩ := late J he
      conv_rhs at hs => rw [heq]
      have hf := ((J.prime.coprime_iff_not_dvd.mpr hnd).pow_left _).dvd_of_dvd_mul_left hs
      exact ⟨_,hg.trans (by omega),fun z hz =>
        ⟨satisfies_of_dvd hf (hu z hz),H.centerSlice.grad_regular _ hq' z⟩⟩
    · exact ⟨_,h₂.trans (by omega),fun z hz =>
        ⟨satisfies_of_dvd hs (hv z hz).2.2.1,H.side_left hpr hi z⟩⟩
    · exact ⟨_,h₃.trans (by omega),fun z hz =>
        ⟨satisfies_of_dvd hs (hv z hz).2.2.2,H.side_right hpr hi z⟩⟩
    exact ⟨_,h₀.trans (by omega),fun z hz =>
      ⟨satisfies_of_dvd hs (hv z hz).1,offset_regular hpr _ z⟩⟩
  intro t ht
  simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨dvd_mul_right _ _,h₀.trans (by omega),fun z hz => (hv z hz).1⟩
  · exact ⟨Nat.mul_dvd_mul_left _ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)),
      h₁.trans (by omega),fun z hz => (hv z hz).2.1⟩
  · exact ⟨Nat.mul_dvd_mul_left _ ((dvd_mul_left _ _).trans (dvd_mul_right _ _)),
      h₂.trans (by omega),fun z hz => (hv z hz).2.2.1⟩
  exact ⟨Nat.mul_dvd_mul_left _ (dvd_mul_left _ _),h₃.trans (by omega),fun z hz => (hv z hz).2.2.2⟩

end BoxMoments.Periods.Frame.System.Chart
