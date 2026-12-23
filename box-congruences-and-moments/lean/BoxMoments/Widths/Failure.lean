module

public import BoxMoments.Widths.Setup

/-!
# A failing subset and the complementary modulus

The first subsum has order dividing d. Reducing modulo q/d kills it.
The two natural volume factors already have the desired product bound
for arbitrary lengths, including long boxes.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ι : Type*} {q d r : ℕ} [NeZero q] [NeZero r]

theorem coset_scale {U V : ℝ} (hu : 1 ≤ U) (hv : 1 ≤ V)
    (hd : (d:ℝ) ≤ U) (he : d*r = q) :
    density q U * density r V ≤ density q (U*V) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (NeZero.pos r)
  have hu0 := zero_le_one.trans hu
  have hv0 := zero_le_one.trans hv
  have hh : V / r ≤ U * V / q := by
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hr) hq,← he,Nat.cast_mul]
    rw [← mul_assoc,mul_comm V]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hv0) (Nat.cast_nonneg _)
  rcases le_total U q with h|h
  · rw [density,max_eq_left ((div_le_one hq).mpr h),one_mul]
    exact max_le_max le_rfl hh
  · have ht : density r V ≤ V := max_le hv (div_le_self hv0 hr)
    rw [density,max_eq_right ((one_le_div hq).mpr h)]
    refine (mul_le_mul_of_nonneg_left ht (div_nonneg hu0 hq.le)).trans ?_
    rw [div_mul_eq_mul_div]
    exact le_max_right _ _

variable [DecidableEq ι]

omit [NeZero q] in
theorem restrict_profile (f : ι → Input q) (J : Finset ι) (hr : r ∣ q) :
    mass univ (profile (box (restrict J (fun i => (f i).s)))
      (fun b => ZMod.castHom hr (ZMod r) (event (fun i => (f i).phase) J b))
      (absolute (tensor (restrict J (fun i => (f i).w))))) =
    moment (fun i => (f i).reduce hr) J := by
  rw [moment_eq,mixed_profile,← tensor_absolute]
  congr 1
  funext u
  rw [profile,profile]
  congr 1
  ext b
  simp only [fibre,mem_filter]
  apply and_congr_right
  intro hb
  have hz : ZMod.castHom hr (ZMod r) (event (fun i => (f i).phase) J b) =
      total (restrict J fun i => ((f i).reduce hr).phase) b := by
    rw [event,map_sum,total]
    exact sum_congr rfl fun i _ => ((f i.val).reduce_phase hr (b i) (mem_box.mp hb i)).symm
  rw [hz]

theorem original_profile (f : ι → Input q) (J : Finset ι) :
    mass univ (profile (box (restrict J (fun i => (f i).s)))
      (event (fun i => (f i).phase) J) (absolute (tensor (restrict J (fun i => (f i).w))))) =
    moment (fun i => (f i).positive) J := by
  simpa only [Input.positive,ZMod.castHom_self,RingHom.id_apply] using restrict_profile f J (dvd_refl q)

variable [Fintype ι]

def subtotal (f : ι → Input q) (J : Finset ι) := subsum (fun i => (f i).phase) J

def regionMass (f : ι → Input q) (E : Finset (ι → ℤ)) :=
  mass univ (profile E (subtotal f univ) (absolute (tensor (fun i => (f i).w))))

theorem bad_split {E : Finset (ι → ℤ)} (f : ι → Input q) (J : Finset ι)
    (he : E ⊆ box fun i => (f i).s) (hd : d ∣ q)
    (ho : ∀ x ∈ E, addOrderOf (subtotal f J x) ∣ d) :
    let : NeZero (q/d) := ⟨(Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (NeZero.pos q)).ne'⟩
    regionMass f E ≤ moment (fun i => (f i).positive) J *
      moment (fun i => (f i).reduce (Nat.div_dvd_of_dvd hd)) Jᶜ := by
  let : NeZero (q/d) := ⟨(Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (NeZero.pos q)).ne'⟩
  let g := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (q/d))
  have hk (x : ι → ℤ) (hx : x ∈ E) : g (subtotal f J x) = 0 := by
    exact (ZMod.cast_eq_val (R := ZMod (q/d)) (subtotal f J x)).trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr ((order_dvd_iff_val hd _).mp (ho x hx)))
  dsimp only
  rw [← original_profile,← restrict_profile f Jᶜ (Nat.div_dvd_of_dvd hd)]
  exact coset_profile he (fun i => (f i).phase) (fun i => (f i).w) J g.toAddMonoidHom hk

end BoxMoments.Widths
