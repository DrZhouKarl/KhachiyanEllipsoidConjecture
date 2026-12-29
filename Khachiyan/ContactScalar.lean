import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Scalar compensation in Appendix E

Taking a primitive explicitly avoids a separate division by the height. The
argument works at zero and at both endpoints of the interval of heights.
-/

noncomputable section
open Set
namespace Khachiyan.Contact

/-- The error after replacing the integrand by its cubic majorant. -/
private def remainder (s r : ℝ) :=
  Real.log (1 - r*s) + r*s - s^2 * (Real.log (1+r) - r) + (4/9*s^2*(1+s))*r^3

private theorem remainder_deriv {s r : ℝ} (hs : s ≤ 1) (hr : r ∈ Icc (0 : ℝ) (1/2)) :
    HasDerivAt (remainder s)
      (s^2*(1+s)*r^2*(4/3 - 1/((1-r*s)*(1+r)))) r := by
  have h₁ : 0 < 1 - r*s := by nlinarith [hr.1, hr.2]
  have h₂ : 0 < 1 + r := by linarith [hr.1]
  have d := hasDerivAt_id' r
  have h := (((((d.mul_const s).const_sub 1).log h₁.ne').add (d.mul_const s)).sub
    ((((d.const_add 1).log h₂.ne').sub d).const_mul (s^2))).add
      ((d.pow 3).const_mul (4/9*s^2*(1+s)))
  convert h using 1
  · rfl
  norm_num
  have hh : 1 - s*r ≠ 0 := by linarith
  have hm : 1 - r*s ≠ 0 := h₁.ne'
  field_simp [hm, hh, h₂.ne']
  ring

/-- The pointwise logarithm estimate, including the factor 1/18. -/
theorem height_log_lower {s : ℝ} (hl : -1 ≤ s) (hu : s ≤ 1) :
    -s/2 + (Real.log (3/2) - 1/2)*s^2 - (s^2+s^3)/18 ≤ Real.log (1-s/2) := by
  have hm : MonotoneOn (remainder s) (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (remainder_deriv hu hr).continuousAt.continuousWithinAt)
      (fun r hr => (remainder_deriv hu (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have h := interior_subset hr
    rw [(remainder_deriv hu h).deriv]
    have hh : 3/4 ≤ (1-r*s)*(1+r) := by
      have e := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.1 hu)
        (show 0 ≤ 1 + r by linarith [h.1])
      nlinarith [h.1,h.2]
    have hq : 0 ≤ 4/3 - 1/((1-r*s)*(1+r)) :=
      sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (1-r*s)*(1+r))).mpr (by linarith))
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)) hq
  have h := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  unfold remainder at h
  rw [show (1:ℝ)/2*s = s/2 by ring, show (1:ℝ)+1/2 = 3/2 by norm_num] at h
  simp only [zero_mul, sub_zero, add_zero, Real.log_one, mul_zero, zero_pow (by decide : 3 ≠ 0)] at h
  linarith

/-- The rank-one update repays at least (1+T)/12. -/
theorem gain_log_lower {T : ℝ} (hu : T ≤ 1) :
    Real.log (4/3) + (1+T)/12 ≤ Real.log ((3-T)/(2-T)) := by
  have h₂ : 0 < 2-T := by linarith
  have h₃ : 0 < 3-T := by linarith
  have h := Real.one_sub_inv_le_log_of_pos
    (show 0 < ((3-T)/(2-T))/(4/3) by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h' : (1+T)/12 ≤ 1 - (((3-T)/(2-T))/(4/3))⁻¹ := by
    rw [inv_div]
    field_simp
    nlinarith [sq_nonneg (1+T)]
  linarith

end Khachiyan.Contact
