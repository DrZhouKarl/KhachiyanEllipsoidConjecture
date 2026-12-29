/-
Adapted from DrZhouKarl/SharpContractionCutJohnEllipsoid at
c680a017310bdb7a19bc8e087145d4658f1b980f. Copyright (c) 2026 Zhou Longfei.
See THIRD_PARTY_NOTICES.md for the MIT license and source map.
-/
import Khachiyan.ContactFrame
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Log determinant of a reweighted frame and its rank-one update

The proof of the frame inequality is Jensen's inequality in the eigenbasis
of the reweighted matrix. No special choice of the weights is needed.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Set
namespace Khachiyan.Contact
variable {n N : ℕ}

def axisMoment (B : MatR n) (v : V n) : ℝ :=
  ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) B v⟫

def inverseAxisMoment (B : MatR n) (v : V n) : ℝ := axisMoment B⁻¹ v

theorem inverse_axis_cauchy (B : MatR n) (hB : B.PosDef) (v : V n) (hv : ‖v‖ = 1) :
    1 ≤ axisMoment B v*inverseAxisMoment B v := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have he : B*ᵥ (B⁻¹*ᵥ v.ofLp) = v.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hu, Matrix.one_mulVec]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← Khachiyan.inner_eq_dotProduct, real_inner_self_eq_norm_sq, hv, one_pow]
  have h := hB.star_dotProduct_mulVec_mul_le v.ofLp (B⁻¹*ᵥv.ofLp)
  simp only [star_trivial, he, hvv, one_mul] at h
  rw [dotProduct_comm (B⁻¹*ᵥv.ofLp) v.ofLp] at h
  simpa only [axisMoment, inverseAxisMoment, Khachiyan.inner_matrix_action] using h

namespace JohnFrame
variable (F : JohnFrame n N)

/-- Reweight the old normals without the new plane. -/
def gram (d : Fin N → ℝ) : MatR n := ∑ i, (F.weight i * d i) • outer (F.contact i)

theorem gram_lower {d : Fin N → ℝ} {b : ℝ} (hd : ∀ i, b ≤ d i) :
    (b • (1 : MatR n)) ≤ F.gram d := by
  rw [matrix_le_iff]
  have he : F.gram d - b • (1 : MatR n) =
      ∑ i, (F.weight i * (d i-b)) • outer (F.contact i) := by
    unfold gram
    rw [← F.second_moment, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, sub_smul, smul_smul, mul_comm b]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun i _ => (outer_posSemidef _).smul
    (mul_nonneg (F.weight_pos i).le (sub_nonneg.mpr (hd i))))

theorem gram_axis (d : Fin N → ℝ) (x : V n) :
    axisMoment (F.gram d) x = ∑ i, (F.weight i * ⟪F.contact i, x⟫^2) * d i := by
  rw [axisMoment, ← trace_action_outer, Matrix.trace_mul_comm]
  simp only [gram, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, trace_action_outer, outer_action, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x]
  ring

/-- Jensen in each eigendirection, followed by Parseval on each contact. -/
theorem gram_logdet (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : (F.gram d).PosDef) :
    ∑ i, F.weight i * Real.log (d i) ≤ Real.log (F.gram d).det := by
  let e := hp.isHermitian.eigenvectorBasis
  let p (j : Fin n) (i : Fin N) := F.weight i * ⟪F.contact i, e j⟫^2
  have hrow (j : Fin n) : ∑ i, p j i = 1 := by
    unfold p
    rw [F.scalar_second_moment, e.orthonormal.1 j, one_pow]
  have hcol (i : Fin N) : ∑ j, p j i = F.weight i := by
    unfold p
    rw [← Finset.mul_sum, e.sum_sq_inner_left, F.contact_unit, one_pow, mul_one]
  have hev (j : Fin n) : hp.isHermitian.eigenvalues j = ∑ i, p j i * d i := by
    rw [← show axisMoment (F.gram d) (e j) = ∑ i, p j i * d i from F.gram_axis d (e j)]
    rw [hp.isHermitian.eigenvalues_eq, axisMoment, inner_matrix_action, star_trivial]
    rfl
  have hJ (j : Fin n) :
      ∑ i, p j i * Real.log (d i) ≤ Real.log (hp.isHermitian.eigenvalues j) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun i _ => show 0 ≤ p j i from mul_nonneg (F.weight_pos i).le (sq_nonneg _))
      (hrow j) (fun i _ => show d i ∈ Ioi (0 : ℝ) from hd i)
    rw [hev]
    simpa only [smul_eq_mul] using h
  rw [Spectral.det_eq_prod hp.isHermitian, Real.log_prod (fun i _ => (hp.eigenvalues_pos i).ne')]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hJ j)
  rw [Finset.sum_comm] at h
  simpa only [← Finset.sum_mul, hcol] using h

end JohnFrame
end Khachiyan.Contact
