import Khachiyan.ContactWeights
import Khachiyan.ContactScalar
import Khachiyan.Resolvent

/-! # Third-moment compensation in Appendix E

Only the elementary log-determinant identity for a rank-one update is needed
from Resolvent. Neither proof of the fractional-power trace bound is used.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Matrix Set
namespace Khachiyan.Contact.JohnFrame

variable {n N : ℕ} (F : JohnFrame n N)

def third (v : V n) : ℝ := ∑ i, F.weight i * F.height v i ^ 3

theorem second {v : V n} (hv : ‖v‖ = 1) :
    ∑ i, F.weight i * F.height v i ^ 2 = 1 := by
  unfold height
  rw [F.scalar_second_moment, hv, one_pow]

theorem third_le {v : V n} (hv : ‖v‖ = 1) : F.third v ≤ 1 := by
  refine le_trans ?_ (F.second hv).le
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.weight_pos i).le
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) (F.heights_bounds v hv i).2

/-- The exact identity (E.3). All three moment constraints enter here. -/
theorem height_defect [NeZero n] {v : V n} (hv : ‖v‖ = 1) :
    1 + F.third v - 1/(n : ℝ) =
      ∑ i, F.weight i * (1 + F.height v i) * (F.height v i - 1/(n : ℝ))^2 := by
  let b : ℝ := 1/(n : ℝ)
  have he (i : Fin N) :
      F.weight i * (1 + F.height v i) * (F.height v i - b)^2 =
       F.weight i * F.height v i ^ 3 +
       (1-2*b) * (F.weight i * F.height v i ^ 2) +
       (b^2-2*b) * (F.weight i * F.height v i) + b^2 * F.weight i := by ring
  have hf : ∑ i, F.weight i * F.height v i = 0 := F.scalar_first_moment v
  change 1 + F.third v - b = ∑ i, F.weight i * (1 + F.height v i) * (F.height v i - b)^2
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, F.second hv, hf, F.weight_sum]
  unfold third b
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem third_lower [NeZero n] {v : V n} (hv : ‖v‖ = 1) :
    1/(n : ℝ) ≤ 1 + F.third v := by
  rw [← sub_nonneg, F.height_defect hv]
  apply Finset.sum_nonneg
  intro i _
  have hl : -1 ≤ F.height v i := (F.heights_bounds v hv i).1
  exact mul_nonneg (mul_nonneg (F.weight_pos i).le (by linarith)) (sq_nonneg _)

theorem Q_half_axis {v : V n} (hv : ‖v‖ = 1) :
    axisMoment (F.Q v (1/2)) v = 1 - F.third v / 2 := by
  have he (i : Fin N) :
      F.weight i * ⟪F.contact i, v⟫^2 * F.factor v (1/2) i =
        F.weight i * F.height v i ^ 2 - F.weight i * F.height v i ^ 3 / 2 := by
    unfold factor height
    ring
  rw [Q, F.gram_axis]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, F.second hv, ← Finset.sum_div, third]

/-- Equation (E.5). The positive update contributes the logarithm of a
rational function of the third moment. -/
theorem logdet_reduction {v : V n} (hv : ‖v‖ = 1) :
    (∑ i, F.weight i * Real.log (1-F.height v i/2)) +
      Real.log ((3-F.third v)/(2-F.third v)) ≤ Real.log (F.M v (1/2)).det := by
  have hp := F.Q_posDef hv (t := 1/2) (by norm_num) (by norm_num)
  have hj := F.gram_logdet (F.factor v (1/2))
    (fun i => lt_of_lt_of_le (by norm_num) (F.factor_lower hv (by norm_num) i)) hp
  have he (i : Fin N) : F.factor v (1/2) i = 1 - F.height v i/2 := by unfold factor; ring
  simp_rw [he] at hj
  have hc := inverse_axis_cauchy _ hp v hv
  rw [F.Q_half_axis hv] at hc
  have ht := F.third_le hv
  have hd : 0 < 2-F.third v := by linarith
  have hg : (3-F.third v)/(2-F.third v) ≤
      1 + (1/2)*inverseAxisMoment (F.Q v (1/2)) v := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have hr := Real.log_le_log (div_pos (by linarith) hd) hg
  have hrank := Resolvent.log_det_add_smul_outer hp v (t := 1/2) (by norm_num)
  change Real.log (F.M v (1/2)).det - Real.log (F.Q v (1/2)).det =
    Real.log (1 + (1/2)*inverseAxisMoment (F.Q v (1/2)) v) at hrank
  rw [← hrank] at hr
  change _ ≤ Real.log (F.Q v (1/2)).det at hj
  linarith

theorem weighted_log_lower {v : V n} (hv : ‖v‖ = 1) :
    Real.log (3/2) - 1/2 - (1+F.third v)/18 ≤
      ∑ i, F.weight i * Real.log (1-F.height v i/2) := by
  let c := Real.log (3/2) - 1/2
  have h (i : Fin N) :
      -(F.weight i * F.height v i)/2 + c * (F.weight i * F.height v i ^ 2) -
        (F.weight i * F.height v i ^ 2 + F.weight i * F.height v i ^ 3)/18 ≤
      F.weight i * Real.log (1 - F.height v i/2) := by
    have hs := F.heights_bounds v hv i
    have hl := mul_le_mul_of_nonneg_left (height_log_lower hs.1 hs.2) (F.weight_pos i).le
    unfold c height
    linarith
  have hf : ∑ i, F.weight i * F.height v i = 0 := F.scalar_first_moment v
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hf, F.second hv] at hl
  simpa only [c, third, neg_zero, zero_div, zero_add, mul_one] using hl

/-- The dimension-dependent logarithmic improvement (E.6). -/
theorem logdet_half [NeZero n] {v : V n} (hv : ‖v‖ = 1) :
    Real.log 2 - 1/2 + 1/(36*(n : ℝ)) ≤ Real.log (F.M v (1/2)).det := by
  have he : Real.log (3/2) + Real.log (4/3) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := F.third_lower hv
  rw [show 1/(36*(n : ℝ)) = 1/(n : ℝ)/36 by ring]
  linarith only [he, h, F.logdet_reduction hv, F.weighted_log_lower hv,
    gain_log_lower (F.third_le hv)]

end Khachiyan.Contact.JohnFrame
