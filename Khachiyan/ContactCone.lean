import Khachiyan.AppendixE
import Khachiyan.ConeLimit

/-! # Why choose weight one half?

Use the actual cone normals and coefficients of C02. The transverse
dimension is m, so the paper's n is m+1. The limiting maximizer motivates
the weight, but is not a hypothesis of the upper bound.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Matrix Filter Topology
namespace Khachiyan.Cone
variable {m : ℕ}

def outward (m : ℕ) : V (m+1) := join 1 0

theorem contact_height (m : ℕ) (i : ContactIndex m) :
    ⟪contactNormal m i, outward m⟫ =
      Sum.elim (fun _ : Unit => (-1 : ℝ)) (fun _ => 1 / ((m : ℝ)+1)) i := by
  rw [real_inner_comm, outward, inner_join_left]
  rcases i with u | ⟨j,b⟩ <;> simp [contactNormal, sideNormal]

/-- The matrix M(t) indexed by the original (pole, signed side) contact set. -/
def contactMatrix (m : ℕ) (t : ℝ) : MatR (m+1) :=
  (∑ i, (contactWeight m i * (1 - t * ⟪contactNormal m i, outward m⟫)) •
    outer (contactNormal m i)) + t • outer (outward m)

theorem contactMatrix_eq (hm : 1 ≤ m) (t : ℝ) :
    contactMatrix m t =
      (1 - t/((m : ℝ)+1)) • (1 : MatR (m+1)) + (2*t) • outer (outward m) := by
  let b := 1 - t/((m : ℝ)+1)
  have he (i : ContactIndex m) :
      (contactWeight m i * (1 - t * ⟪contactNormal m i, outward m⟫)) •
        outer (contactNormal m i) =
      b • (contactWeight m i • outer (contactNormal m i)) +
        (if i = Sum.inl () then t • outer (outward m) else 0) := by
    rw [contact_height, smul_smul]
    rcases i with ⟨⟩ | j
    · have h : outer (contactNormal m (.inl ())) = outer (outward m) := by
        ext i j
        simp only [contactNormal, outward, outer_apply]
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [ite_eq_left rfl, h, ← add_smul]
      congr 1
      simp only [contactWeight, baseWeight, Sum.elim_inl, b]
      field_simp
      ring
    · simp only [Sum.elim_inr, reduceCtorEq, ite_false, add_zero]
      congr 1
      unfold b
      ring
  unfold contactMatrix
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, contact_second_moment hm,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), add_assoc, ← add_smul, ← two_mul]

theorem contactMatrix_det (hm : 1 ≤ m) (t : ℝ) :
    (contactMatrix m t).det =
      (1 + (2 - 1/((m : ℝ)+1))*t) * (1-t/((m : ℝ)+1))^m := by
  let d : Fin (m+1) → ℝ :=
    Fin.cons (1 + (2 - 1/((m : ℝ)+1))*t) (fun _ => 1-t/((m : ℝ)+1))
  have he : contactMatrix m t = Matrix.diagonal d := by
    rw [contactMatrix_eq hm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      outer_apply, outward, Matrix.diagonal_apply, d]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
      ring
    · simp [Ne.symm (Fin.succ_ne_zero j)]
    · simp
    · simp
  rw [he, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [d]

theorem tendsto_contactMatrix_det (t : ℝ) :
    Tendsto (fun m : ℕ => (contactMatrix m t).det) atTop (𝓝 ((1+2*t)*Real.exp (-t))) := by
  have hat : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun m : ℕ => t/((m : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hat
  have hg : Tendsto (fun m : ℕ => (m : ℝ)*(-t/((m : ℝ)+1))) atTop (𝓝 (-t)) := by
    have he (m : ℕ) : (m : ℝ)*(-t/((m : ℝ)+1)) = -t + t/((m : ℝ)+1) := by
      field_simp
      ring
    simp_rw [he]
    simpa using hz.const_add (-t)
  have hh := (show Tendsto (fun m : ℕ => 1+2*t-t/((m : ℝ)+1)) atTop (𝓝 (1+2*t)) by
    simpa using hz.const_sub (1+2*t)).mul (Real.tendsto_one_add_pow_exp_of_tendsto hg)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [contactMatrix_det hm]
  simp only [neg_div, sub_eq_add_neg]
  ring

/-- The limiting determinant has a strict global maximum at t = 1/2. -/
theorem limiting_det_lt {t : ℝ} (ht : t ≠ 1/2) :
    (1+2*t)*Real.exp (-t) < (1+2*(1/2))*Real.exp (-(1/2)) := by
  have h := Real.add_one_lt_exp (show t - 1/2 ≠ 0 by exact sub_ne_zero.mpr ht)
  have he : Real.exp (t-1/2)*Real.exp (-t) = Real.exp (-(1/2)) := by
    rw [← Real.exp_add]
    ring_nf
  nlinarith only [he, mul_lt_mul_of_pos_right h (Real.exp_pos (-t))]

/-- Squeeze the true cone ratios using the contact proof of the upper
bound and the common feasible-ellipsoid lower bound from C03. -/
theorem tendsto_volumeRatio_contact : Tendsto volumeRatio atTop (𝓝 rStar) := by
  apply tendsto_lowerBound.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact lowerBound_le_volumeRatio hm
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [volumeRatio, cut_eq_canonical_cut hm]
    exact (appendixE_ratio (isConvexBody_body hm) (cutNormal_ne_zero m)).trans Contact.rate_lt.le

end Khachiyan.Cone
