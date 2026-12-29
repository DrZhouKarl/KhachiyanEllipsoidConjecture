/-
Adapted from DrZhouKarl/SharpContractionCutJohnEllipsoid at
c680a017310bdb7a19bc8e087145d4658f1b980f. Copyright (c) 2026 Zhou Longfei.
See THIRD_PARTY_NOTICES.md for the MIT license and source map.
-/
import Khachiyan.ContactCertificate

/-! # Supporting frames and their first two moments (E.2) -/

noncomputable section
open scoped RealInnerProductSpace BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Set
namespace Khachiyan.Contact

structure JohnFrame (n N : ℕ) where
  contact : Fin N → V n
  weight : Fin N → ℝ
  contact_unit : ∀ i, ‖contact i‖ = 1
  weight_pos : ∀ i, 0 < weight i
  first_moment : ∑ i, weight i • contact i = 0
  second_moment : ∑ i, weight i • outer (contact i) = 1

namespace JohnFrame
variable {n N : ℕ} (F : JohnFrame n N)

def Supports (K : Set (V n)) : Prop := ∀ i, ∀ x ∈ K, ⟪F.contact i, x⟫ ≤ 1

theorem weight_sum : ∑ i, F.weight i = (n : ℝ) :=
  Khachiyan.contact_weights_sum F.contact F.weight F.contact_unit F.second_moment

theorem scalar_first_moment (x : V n) :
    ∑ i, F.weight i * ⟪F.contact i, x⟫ = 0 := by
  have h := congrArg (fun y : V n => ⟪y, x⟫) F.first_moment
  simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h

theorem reconstruction (x : V n) :
    ∑ i, (F.weight i * ⟪F.contact i, x⟫) • F.contact i = x := by
  have h := congrArg (fun A : MatR n => A *ᵥ x.ofLp) F.second_moment
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have ho (i : Fin N) : outer (F.contact i) *ᵥ x.ofLp =
      ⟪F.contact i, x⟫ • (F.contact i).ofLp := by
    have hi := congrArg (fun y : V n => y.ofLp)
      (Khachiyan.outer_action (F.contact i) x)
    simpa only [Khachiyan.matrix_action_ofLp, WithLp.ofLp_smul] using hi
  simp only [ho, smul_smul] at h
  ext j
  have hj := congrFun h j
  simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using hj

theorem scalar_second_moment (x : V n) :
    ∑ i, F.weight i * ⟪F.contact i, x⟫^2 = ‖x‖^2 := by
  have h := congrArg (fun y : V n => ⟪y, x⟫) (F.reconstruction x)
  simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq,
    pow_two, mul_assoc] using h

theorem heights_bounds (v : V n) (hv : ‖v‖ = 1) (i : Fin N) :
    -1 ≤ ⟪F.contact i, v⟫ ∧ ⟪F.contact i, v⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm (F.contact i) v
  rw [F.contact_unit i, hv, mul_one] at h
  exact abs_le.mp h

end JohnFrame

variable {n : ℕ}

/-- The trace-to-determinant step in (E.4) uses a positive definite conjugate. -/
theorem det_mul_le_one_of_trace {A M : MatR n} (hA : A.PosDef) (hM : M.PosDef)
    (ht : (A*M).trace ≤ (n : ℝ)) : A.det * M.det ≤ 1 := by
  have hS : (CFC.sqrt M).PosDef := by
    rw [CFC.sqrt_eq_rpow]
    exact Khachiyan.Spectral.rpow_posDef hM _
  have hsym : (CFC.sqrt M)ᴴ = CFC.sqrt M := hS.isHermitian
  have hY := hA.conjTranspose_mul_mul_same hS.mulVec_injective
  rw [hsym] at hY
  have htrace : (CFC.sqrt M * A * CFC.sqrt M).trace = (A*M).trace := by
    rw [Matrix.trace_mul_cycle,
      CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.trace_mul_comm]
  have hdet : (CFC.sqrt M * A * CFC.sqrt M).det = A.det * M.det := by
    calc
      _ = A.det * (CFC.sqrt M * CFC.sqrt M).det := by
        simp only [Matrix.det_mul]
        ring
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hyt : (CFC.sqrt M * A * CFC.sqrt M).trace ≤ (n : ℝ) := by
    rw [htrace]
    exact ht
  have h := Khachiyan.det_le_one_of_trace_le hY hyt
  rwa [hdet] at h

end Khachiyan.Contact
