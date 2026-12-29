import Khachiyan.ContactBound
import Khachiyan.JohnNecessity
import Khachiyan.GeometricBound

/-! # Appendix E. A second proof of the central-cut theorem

The supporting frame is obtained from maximality. No frame, spectral
constraint or auxiliary estimate is required of the caller. The final
statement uses the same central halfspace and Lebesgue volume as T01.
-/

noncomputable section
open scoped RealInnerProductSpace ENNReal
open Matrix Set MeasureTheory

namespace Khachiyan
namespace Contact

variable {n N : ℕ} [NeZero n]

/-- The factor in (E.1), written using the uniform constant. -/
def rate (n : ℕ) : ℝ := rStar * Real.exp (-(1/(36*(n : ℝ))))

omit [NeZero n] in
theorem rate_pos (n : ℕ) : 0 < rate n := mul_pos rStar_pos (Real.exp_pos _)

theorem rate_lt : rate n < rStar := by
  have h : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact mul_lt_of_lt_one_right rStar_pos (Real.exp_lt_one_iff.mpr (by apply neg_neg_of_pos; positivity))

/-- Combine (E.4) and the compensated log-determinant estimate. -/
theorem JohnFrame.det_le_rate (F : JohnFrame n N) {K : Set (V n)}
    (hs : F.Supports K) {a v : V n} {A : MatR n} (ha : IsFeasible K a A)
    (hv : ‖v‖ = 1) (hc : ∀ x ∈ ellipsoid a A, ⟪v, x⟫ ≤ 0) :
    A.det ≤ rate n := by
  have hp := (F.M_posDef hv (t := 1/2) (by norm_num) (by norm_num)).det_pos
  have hd := F.det_certificate hs ha hv hc (t := 1/2) (by norm_num) (by norm_num)
  have hl := Real.log_le_log (mul_pos ha.1.det_pos hp) hd
  rw [Real.log_mul ha.1.det_pos.ne' hp.ne', Real.log_one] at hl
  apply (Real.log_le_log_iff ha.1.det_pos (rate_pos _)).mp
  rw [rate, Real.log_mul rStar_pos.ne' (Real.exp_pos _).ne', rStar,
    Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_exp]
  linarith only [hl, F.logdet_half hv]

/-- Necessity supplies (E.2). The repository retains the inward halfspace,
so its normal is negated before applying the outward-normal certificate. -/
theorem normalized_det_le_rate {K : Set (V n)} (hK : IsConvexBody K)
    (hj : IsJohnNormalized K) {p : V n} (hp : p ≠ 0)
    {a : V n} {A : MatR n} (ha : IsFeasible (K ∩ centralHalfspace 0 p) a A) :
    A.det ≤ rate n := by
  obtain ⟨N, F, hs⟩ := exists_supporting_frame (Nat.pos_of_ne_zero (NeZero.ne n)) hK hj
  let v : V n := -(‖p‖⁻¹ • p)
  have hpos := norm_pos_iff.mpr hp
  have hv : ‖v‖ = 1 := by
    rw [show v = -(‖p‖⁻¹ • p) from rfl, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  refine F.det_le_rate hs ⟨ha.1, ha.2.trans inter_subset_left⟩ hv ?_
  intro x hx
  have hi : 0 ≤ ⟪p, x-0⟫ := (ha.2 hx).2
  rw [sub_zero] at hi
  dsimp [v]
  rw [inner_neg_left, real_inner_smul_left]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hpos.le) hi)

/-- Affine transport for every feasible candidate, with no optimality
assumption on the ellipsoid after the cut. -/
theorem candidate_ratio_le {K : Set (V n)} (hK : IsConvexBody K)
    {c p : V n} {S : MatR n} (hj : IsMaxDet K c S) (hp : p ≠ 0)
    {a : V n} {A : MatR n} (ha : IsFeasible (K ∩ centralHalfspace c p) a A) :
    (volume (ellipsoid a A)).toReal / (maxEllipsoidVolume K).toReal ≤ rate n := by
  have hf := ha.normalize c hj.posDef
  rw [normalizedBody_cut hj.posDef] at hf
  have hd := normalized_det_le_rate (hK.normalizedBody c hj.posDef)
    hj.isJohnNormalized (normalized_normal_ne_zero hj.posDef hp) hf
  rw [normalized_shape_det hj.posDef ha.1] at hd
  rwa [volume_ellipsoid_real_ratio hj ha.1]

end Contact

variable {n : ℕ} [NeZero n]

/-- Appendix E, equation (E.1), as an actual volume ratio in each positive dimension. -/
theorem appendixE_ratio {K : Set (V n)} (hK : IsConvexBody K) {p : V n} (hp : p ≠ 0) :
    (maxEllipsoidVolume (K ∩ centralHalfspace (johnCenter K) p)).toReal /
      (maxEllipsoidVolume K).toReal ≤ rStar * Real.exp (-(1/(36*(n : ℝ)))) := by
  obtain ⟨a, A, hcut⟩ := exists_isMaxDet (john_center_cut_isConvexBody hK hp)
  rw [hcut.maxEllipsoidVolume_eq]
  exact Contact.candidate_ratio_le hK (john_isMaxDet hK) hp hcut.feasible

/-- The strengthened bound on the extended nonnegative reals. -/
theorem appendixE_volume {K : Set (V n)} (hK : IsConvexBody K) {p : V n} (hp : p ≠ 0) :
    maxEllipsoidVolume (K ∩ centralHalfspace (johnCenter K) p) ≤
      ENNReal.ofReal (Contact.rate n) * maxEllipsoidVolume K := by
  have h := (div_le_iff₀ (john_isMaxDet hK).maxEllipsoidVolume_toReal_pos).mp
    (appendixE_ratio hK hp)
  have ht := ENNReal.ofReal_le_ofReal h
  change _ ≤ ENNReal.ofReal (Contact.rate n * (maxEllipsoidVolume K).toReal) at ht
  rwa [ENNReal.ofReal_mul (Contact.rate_pos n).le,
    ENNReal.ofReal_toReal (john_center_cut_isConvexBody hK hp).maxEllipsoidVolume_lt_top.ne,
    ENNReal.ofReal_toReal hK.maxEllipsoidVolume_lt_top.ne] at ht

/-- A second proof of the exact statement of T01. The cone lower bound
in sharp_constant is common to the two proofs. -/
theorem t01_contact {K : Set (V n)} (hK : IsConvexBody K) {p : V n} (hp : p ≠ 0) :
    IsConvexBody (K ∩ centralHalfspace (johnCenter K) p) ∧
      maxEllipsoidVolume (K ∩ centralHalfspace (johnCenter K) p) ≤
        ENNReal.ofReal rStar * maxEllipsoidVolume K := by
  refine ⟨john_center_cut_isConvexBody hK hp, (appendixE_volume hK hp).trans ?_⟩
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Contact.rate_lt (n := n)).le) _

/-- Quantitative nonattainment gives the strict T03 conclusion directly. -/
theorem t03_contact {K : Set (V n)} (hK : IsConvexBody K) {p : V n} (hp : p ≠ 0) :
    (maxEllipsoidVolume (K ∩ centralHalfspace (johnCenter K) p)).toReal <
      rStar * (maxEllipsoidVolume K).toReal :=
  (div_lt_iff₀ (john_isMaxDet hK).maxEllipsoidVolume_toReal_pos).mp
    ((appendixE_ratio hK hp).trans_lt Contact.rate_lt)

end Khachiyan
