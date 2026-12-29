/-
Adapted from DrZhouKarl/SharpContractionCutJohnEllipsoid at
c680a017310bdb7a19bc8e087145d4658f1b980f. Copyright (c) 2026 Zhou Longfei.
See THIRD_PARTY_NOTICES.md for the MIT license and source map.
-/
import Khachiyan.EllipsoidGeometry
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-! # Strict perturbations of the unit ball -/

noncomputable section
open scoped RealInnerProductSpace BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Set
namespace Khachiyan.Contact

section PolarBody
variable {n : ℕ}

def polar (K : Set (V n)) : Set (V n) := {u | ∀ x ∈ K, ⟪u, x⟫ ≤ 1}
def contacts (K : Set (V n)) : Set (V n) := {u | ‖u‖ = 1 ∧ u ∈ polar K}

theorem zero_mem_polar (K : Set (V n)) : (0 : V n) ∈ polar K := by
  intro x hx
  simp

theorem polar_isClosed (K : Set (V n)) : IsClosed (polar K) := by
  have he : polar K = ⋂ x ∈ K, {u : V n | ⟪u, x⟫ ≤ (1 : ℝ)} := by
    ext u; simp [polar]
  rw [he]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem polar_subset_unitBall {K : Set (V n)} (hball : unitBall n ⊆ K) :
    polar K ⊆ unitBall n := by
  intro u hu
  rw [Khachiyan.mem_unitBall]
  by_cases hzero : u = 0
  · simp [hzero]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hzero
    have hx : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    have hunit : (‖u‖⁻¹ : ℝ) • u ∈ unitBall n := by
      rw [Khachiyan.mem_unitBall, hx]
    have h := hu _ (hball hunit)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two] at h
    have he : ‖u‖⁻¹ * (‖u‖ * ‖u‖) = ‖u‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul]
    rwa [he] at h

theorem polar_isCompact {K : Set (V n)} (hball : unitBall n ⊆ K) : IsCompact (polar K) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : V n) 1)
    (polar_isClosed K) (polar_subset_unitBall hball)

theorem contacts_isCompact {K : Set (V n)} (hball : unitBall n ⊆ K) : IsCompact (contacts K) := by
  have he : contacts K = polar K ∩ {u : V n | ‖u‖ = 1} := by
    ext u; simp [contacts, and_comm]
  rw [he]
  exact (polar_isCompact hball).inter_right (isClosed_eq continuous_norm continuous_const)

theorem mem_of_polar_constraints {K : Set (V n)} (hK : IsConvexBody K)
    (hball : unitBall n ⊆ K) {y : V n}
    (hy : ∀ u ∈ polar K, ⟪u, y⟫ ≤ 1) : y ∈ K := by
  by_contra hout
  obtain ⟨f, c, hc, hcy⟩ := geometric_hahn_banach_closed_point hK.2.1 hK.1.isClosed hout
  have hzero : (0 : V n) ∈ K := hball (by simp [Khachiyan.mem_unitBall])
  have hcp : 0 < c := by simpa using hc 0 hzero
  let z : V n := (InnerProductSpace.toDual ℝ (V n)).symm f
  have hz (x : V n) : ⟪z, x⟫ = f x := InnerProductSpace.toDual_symm_apply
  have hup : (c⁻¹ : ℝ) • z ∈ polar K := by
    intro x hx
    rw [real_inner_smul_left, hz]
    have h := mul_lt_mul_of_pos_left (hc x hx) (inv_pos.mpr hcp)
    rw [inv_mul_cancel₀ hcp.ne'] at h
    exact h.le
  have h := hy _ hup
  rw [real_inner_smul_left, hz] at h
  have hl := mul_le_mul_of_nonneg_left h hcp.le
  rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul, mul_one] at hl
  linarith

end PolarBody

section UniformBarrier
variable {X : Type u} [TopologicalSpace X]

theorem uniform_quadratic_barrier {S : Set X} (hS : IsCompact S) (hSn : S.Nonempty)
    (r h q : X → ℝ) (hrc : ContinuousOn r S) (hhc : ContinuousOn h S)
    (hqc : ContinuousOn q S) (hr : ∀ x ∈ S, 0 ≤ r x)
    (hz : ∀ x ∈ S, r x = 0 → h x < 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ e : ℝ, 0 < e → e ≤ delta →
      ∀ x ∈ S, 0 ≤ r x-2*e*h x-e^2*q x := by
  have hgpos : ∀ x ∈ S, 0 < max (r x) (-h x) := by
    intro x hx
    by_cases h0 : r x = 0
    · exact (neg_pos.mpr (hz x hx h0)).trans_le (le_max_right _ _)
    · have hne : 0 ≠ r x := fun he => h0 he.symm
      exact ((hr x hx).lt_of_ne hne).trans_le (le_max_left _ _)
  have hgcont : ContinuousOn (fun x => max (r x) (-h x)) S := hrc.sup hhc.neg
  obtain ⟨xm, hxm, hmin⟩ := hS.exists_isMinOn hSn hgcont
  let m := max (r xm) (-h xm)
  have hm : 0 < m := hgpos xm hxm
  obtain ⟨xM, hxM, hmax⟩ := hS.exists_isMaxOn hSn (hhc.abs.add hqc.abs)
  let M := |h xM|+|q xM|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbds : ∀ x ∈ S, |h x| ≤ M ∧ |q x| ≤ M := by
    intro x hx
    have hb : |h x|+|q x| ≤ M := hmax hx
    constructor <;> linarith [abs_nonneg (h x), abs_nonneg (q x)]
  have hd : 0 < 8*M+1 := by linarith
  refine ⟨min 1 (m/(8*M+1)), lt_min (by norm_num) (div_pos hm hd), ?_⟩
  intro e he hed x hx
  have he1 : e ≤ 1 := hed.trans (min_le_left _ _)
  have heB : e*(8*M+1) ≤ m :=
    (le_div_iff₀ hd).mp (hed.trans (min_le_right _ _))
  have heM : 0 ≤ e*M := mul_nonneg he.le hM
  have he2 : e^2 ≤ e := by nlinarith
  have hq : q x ≤ M := (le_abs_self _).trans (hbds x hx).2
  have hh : h x ≤ M := (le_abs_self _).trans (hbds x hx).1
  have hq2 := mul_le_mul_of_nonneg_left hq (sq_nonneg e)
  have hq1 := mul_le_mul_of_nonneg_right he2 hM
  have hg : m ≤ max (r x) (-h x) := hmin hx
  rcases le_max_iff.mp hg with hrm | hhm
  · have hh2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*e by positivity)
    nlinarith
  · have hhneg : h x ≤ -m := by linarith
    have hh2 := mul_le_mul_of_nonneg_left hhneg (show 0 ≤ 2*e by positivity)
    have hem : e*M ≤ m := by nlinarith
    have hqM := mul_le_mul_of_nonneg_left hem he.le
    nlinarith [hr x hx]

end UniformBarrier

section MatrixPerturbation
def operatorNorm {n : ℕ} (A : MatR n) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

variable {n : ℕ}

theorem identity_smul_posDef (H : MatR n) (hH : H.IsSymm) {r : ℝ}
    (hr : 0 ≤ r) (hsmall : r*operatorNorm H < 1) : (1+r • H).PosDef := by
  have hh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hherm : (1+r • H).IsHermitian :=
    (Matrix.PosDef.one : (1 : MatR n).PosDef).isHermitian.add
      (IsSelfAdjoint.smul (.of_nonneg hr) hh)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hherm
  intro x hx
  let xE : V n := WithLp.toLp 2 x
  have hxE : xE ≠ 0 := by
    intro h; apply hx
    have he := congrArg (fun y : V n => y.ofLp) h
    simpa [xE] using he
  have hnorm := norm_pos_iff.mpr hxE
  have hcs : |⟪xE, Matrix.toEuclideanCLM (𝕜 := ℝ) H xE⟫| ≤ operatorNorm H*‖xE‖^2 := by
    calc
      _ ≤ ‖xE‖*‖Matrix.toEuclideanCLM (𝕜 := ℝ) H xE‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖xE‖*(‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖*‖xE‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm xE) (norm_nonneg _)
      _ = _ := by unfold operatorNorm; ring
  have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hcs).1 hr
  have hp := mul_pos (sub_pos.mpr hsmall) (pow_pos hnorm 2)
  have hquad : ⟪xE, Matrix.toEuclideanCLM (𝕜 := ℝ) (1+r • H) xE⟫ =
      ‖xE‖^2+r*⟪xE, Matrix.toEuclideanCLM (𝕜 := ℝ) H xE⟫ := by
    rw [Khachiyan.inner_matrix_action, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Khachiyan.inner_eq_dotProduct, real_inner_self_eq_norm_sq,
      Khachiyan.inner_matrix_action]
    simp only [smul_eq_mul]
  have hpos : 0 < ⟪xE, Matrix.toEuclideanCLM (𝕜 := ℝ) (1+r • H) xE⟫ := by
    rw [hquad]
    nlinarith
  simpa only [Khachiyan.inner_matrix_action, WithLp.ofLp_toLp, star_trivial] using hpos

theorem determinant_increases_near_identity (H : MatR n) (htrace : 0 < H.trace) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ r : ℝ, 0 < r → r < delta → 1 < (1+r • H).det := by
  let p : Polynomial ℝ :=
    (Matrix.det (1+(Polynomial.X : Polynomial ℝ) • H.map Polynomial.C)).divX.divX
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) p.continuous.abs.continuousOn
  let M := |p.eval x|
  have hM : 0 ≤ M := abs_nonneg _
  have hden : 0 < M+1 := by linarith
  refine ⟨min 1 (H.trace/(M+1)), lt_min (by norm_num) (div_pos htrace hden), ?_⟩
  intro r hr hrd
  have hr1 : r ≤ 1 := (hrd.trans_le (min_le_left _ _)).le
  have hbudget : r*(M+1) < H.trace :=
    (lt_div_iff₀ hden).mp (hrd.trans_le (min_le_right _ _))
  have hbound : |p.eval r| ≤ M := hmax (show r ∈ Icc (-1 : ℝ) 1 by constructor <;> linarith)
  have hlow : -M ≤ p.eval r := (abs_le.mp hbound).1
  have hrem := mul_le_mul_of_nonneg_right hlow (sq_nonneg r)
  have hgain := mul_pos hr (show 0 < H.trace-r*M by linarith)
  have he : (1+r • H).det = 1+H.trace*r+p.eval r*r^2 := Matrix.det_one_add_smul r H
  rw [he]
  nlinarith

end MatrixPerturbation

section FeasiblePerturbation
variable {n : ℕ}

def perturbSlack (u : V n) : ℝ := 1-‖u‖^2
def perturbSlope (a : V n) (H : MatR n) (u : V n) : ℝ :=
  ⟪a, u⟫+⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫
def perturbRemainder (a : V n) (H : MatR n) (u : V n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H u‖^2-⟪a, u⟫^2

theorem perturbation_action (H : MatR n) (e : ℝ) (u : V n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1+e • H) u =
      u+e • Matrix.toEuclideanCLM (𝕜 := ℝ) H u := by
  apply WithLp.ofLp_injective 2
  simp only [Khachiyan.matrix_action_ofLp, WithLp.ofLp_add, WithLp.ofLp_smul,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

theorem perturbation_action_norm_sq (H : MatR n) (e : ℝ) (u : V n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1+e • H) u‖^2 =
      ‖u‖^2+2*e*⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫+
        e^2*‖Matrix.toEuclideanCLM (𝕜 := ℝ) H u‖^2 := by
  rw [perturbation_action, norm_add_sq_real]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem exists_uniform_feasible_perturbation {K : Set (V n)} (hK : IsConvexBody K)
    (hball : unitBall n ⊆ K) (a : V n) (H : MatR n) (hH : H.IsSymm)
    (hcontact : ∀ u ∈ contacts K, perturbSlope a H u < 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ e : ℝ, 0 < e → e ≤ delta →
      IsFeasible K (e • a) (1+e • H) := by
  have hs : ∀ u ∈ polar K, 0 ≤ perturbSlack u := by
    intro u hu
    have hb := Khachiyan.mem_unitBall u |>.mp (polar_subset_unitBall hball hu)
    have hn := norm_nonneg u
    have hp := mul_nonneg (show 0 ≤ 1-‖u‖ by linarith) (show 0 ≤ 1+‖u‖ by linarith)
    unfold perturbSlack
    nlinarith
  have hz : ∀ u ∈ polar K, perturbSlack u = 0 → perturbSlope a H u < 0 := by
    intro u hu hzero
    have hunit : ‖u‖ = 1 := by dsimp [perturbSlack] at hzero; nlinarith [norm_nonneg u]
    exact hcontact u ⟨hunit, hu⟩
  obtain ⟨d, hd, hbarrier⟩ := uniform_quadratic_barrier (polar_isCompact hball)
    ⟨0, zero_mem_polar K⟩ perturbSlack (perturbSlope a H) (perturbRemainder a H)
    (by unfold perturbSlack; fun_prop)
    (by unfold perturbSlope; fun_prop)
    (by unfold perturbRemainder; fun_prop) hs hz
  have ho : 0 ≤ operatorNorm H := norm_nonneg _
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  have dh : 0 < 2*(operatorNorm H+1) := by linarith
  have da : 0 < 2*(‖a‖+1) := by linarith
  refine ⟨min d (min (1/(2*(operatorNorm H+1))) (1/(2*(‖a‖+1)))),
    lt_min hd (lt_min (one_div_pos.mpr dh) (one_div_pos.mpr da)), ?_⟩
  intro e he hed
  have heD : e ≤ d := hed.trans (min_le_left _ _)
  have heH : e ≤ 1/(2*(operatorNorm H+1)) :=
    hed.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heA : e ≤ 1/(2*(‖a‖+1)) :=
    hed.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heHb := (le_div_iff₀ dh).mp heH
  have heAb := (le_div_iff₀ da).mp heA
  have hsmall : e*operatorNorm H < 1 := by nlinarith
  have hPD := identity_smul_posDef H hH he.le hsmall
  refine ⟨hPD, ?_⟩
  intro y hy
  apply mem_of_polar_constraints hK hball
  intro u hu
  have hn := Khachiyan.mem_unitBall u |>.mp (polar_subset_unitBall hball hu)
  have hdot : ⟪a, u⟫ ≤ ‖a‖ := by
    have hcs := real_inner_le_norm a u
    have hb := mul_le_mul_of_nonneg_left hn ha
    simpa only [mul_one] using hcs.trans hb
  have hcenter : 0 < 1-e*⟪a, u⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hdot he.le
    nlinarith
  have hb := hbarrier e he heD u hu
  dsimp [perturbSlack, perturbSlope, perturbRemainder] at hb
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1+e • H) u‖^2 ≤ (1-e*⟪a, u⟫)^2 := by
    rw [perturbation_action_norm_sq]
    nlinarith
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1+e • H) u‖ ≤ 1-e*⟪a, u⟫ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (1+e • H) u)]
  have hsupport := Khachiyan.ellipsoid_support_le hPD.isHermitian.isSymm (v := u) hy
  have hcentereq : ⟪u, e • a⟫ = e*⟪a, u⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
  rw [hcentereq] at hsupport
  linarith

theorem no_strict_contact_improver {K : Set (V n)} (hK : IsConvexBody K)
    (hmax : IsJohnNormalized K) (a : V n) (H : MatR n) (hH : H.IsSymm)
    (htrace : 0 < H.trace) (hcontact : ∀ u ∈ contacts K, perturbSlope a H u < 0) : False := by
  obtain ⟨df, hdf, hf⟩ := exists_uniform_feasible_perturbation hK hmax.unitBall_subset a H hH hcontact
  obtain ⟨dd, hdd, hd⟩ := determinant_increases_near_identity H htrace
  let e := min df dd/2
  have he : 0 < e := half_pos (lt_min hdf hdd)
  have hem : e < min df dd := half_lt_self (lt_min hdf hdd)
  have hedf : e ≤ df := (hem.trans_le (min_le_left _ _)).le
  have hedd : e < dd := hem.trans_le (min_le_right _ _)
  have hle := hmax.det_le (e • a) (1+e • H) (hf e he hedf)
  rw [Matrix.det_one] at hle
  exact (not_lt_of_ge hle) (hd e he hedd)

end FeasiblePerturbation

end Khachiyan.Contact
