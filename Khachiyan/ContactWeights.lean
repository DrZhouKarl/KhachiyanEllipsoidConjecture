import Khachiyan.ContactMatrix

/-! # Balancing a central cut by its supporting contacts (E.4)

The closed halfspace in Appendix E uses the outward normal v. The public
geometric theorem converts the repository's inward normal to this convention.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators MatrixOrder
open Matrix Set
namespace Khachiyan.Contact.JohnFrame

variable {n N : ℕ} (F : JohnFrame n N)

def height (v : V n) (i : Fin N) : ℝ := ⟪F.contact i, v⟫
def factor (v : V n) (t : ℝ) (i : Fin N) : ℝ := 1 - t * F.height v i
def Q (v : V n) (t : ℝ) : MatR n := F.gram (F.factor v t)
def M (v : V n) (t : ℝ) : MatR n := F.Q v t + t • outer v

theorem factor_lower {v : V n} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    1-t ≤ F.factor v t i := by
  exact sub_le_sub_left (mul_le_of_le_one_right ht (F.heights_bounds v hv i).2) _

theorem Q_posDef {v : V n} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (F.Q v t).PosDef := by
  have h := (matrix_le_iff _ _).mp (F.gram_lower (F.factor_lower hv ht))
  have hp := ((Matrix.PosDef.one : (1 : MatR n).PosDef).smul
    (sub_pos.mpr ht')).add_posSemidef h
  rwa [add_sub_cancel] at hp

theorem M_posDef {v : V n} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (F.M v t).PosDef :=
  (F.Q_posDef hv ht ht').add_posSemidef ((outer_posSemidef v).smul ht)

theorem mass (v : V n) (t : ℝ) :
    ∑ i, F.weight i * F.factor v t i = (n : ℝ) := by
  have h (i : Fin N) : F.weight i * F.factor v t i =
      F.weight i - t * (F.weight i * ⟪F.contact i, v⟫) := by unfold factor height; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, F.scalar_first_moment, mul_zero,
    sub_zero, F.weight_sum]

theorem balance (v : V n) (t : ℝ) :
    ∑ i, (F.weight i * F.factor v t i) • F.contact i = -(t • v) := by
  have h (i : Fin N) : F.weight i * F.factor v t i =
      F.weight i - t * (F.weight i * ⟪F.contact i, v⟫) := by unfold factor height; ring
  simp_rw [h, sub_smul, ← smul_smul t]
  rw [Finset.sum_sub_distrib, F.first_moment, ← Finset.smul_sum, F.reconstruction, zero_sub]

/-- The point a + Au is feasible for every unit u. This proves the
linearized support inequality directly. -/
private theorem test_direction {a u : V n} {A : MatR n} (hu : ‖u‖ = 1)
    {b : ℝ} (hs : ∀ x ∈ ellipsoid a A, ⟪u, x⟫ ≤ b) :
    ⟪u, a⟫ + ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫ ≤ b := by
  rw [← inner_add_right]
  exact hs _ ((mem_ellipsoid _ _ _).mpr ⟨u, hu.le, rfl⟩)

/-- Eliminate the unknown center using the exact vector balance. -/
theorem trace_bound {K : Set (V n)} (hs : F.Supports K) {a v : V n} {A : MatR n}
    (ha : ellipsoid a A ⊆ K) (hv : ‖v‖ = 1)
    (hc : ∀ x ∈ ellipsoid a A, ⟪v, x⟫ ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : (A * F.M v t).trace ≤ (n : ℝ) := by
  have hold (i : Fin N) := test_direction (a := a) (A := A) (F.contact_unit i)
    (b := 1) (fun x hx => hs i x (ha hx))
  have hb := congrArg (fun y : V n => ⟪y, a⟫) (F.balance v t)
  simp only [sum_inner, real_inner_smul_left, inner_neg_left] at hb
  have hn (i : Fin N) := mul_nonneg (F.weight_pos i).le
    ((sub_nonneg.mpr ht'.le).trans (F.factor_lower hv ht i))
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hold i) (hn i))
  simp only [mul_add, Finset.sum_add_distrib, mul_one, F.mass, hb] at h
  have hcut := mul_le_mul_of_nonneg_left (test_direction hv hc) ht
  simp only [M, Q, gram, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, trace_action_outer, smul_eq_mul]
  linarith

/-- Equation (E.4), for every weight in [0,1). -/
theorem det_certificate {K : Set (V n)} (hs : F.Supports K) {a v : V n} {A : MatR n}
    (ha : IsFeasible K a A) (hv : ‖v‖ = 1)
    (hc : ∀ x ∈ ellipsoid a A, ⟪v, x⟫ ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : A.det * (F.M v t).det ≤ 1 :=
  det_mul_le_one_of_trace ha.1 (F.M_posDef hv ht ht')
    (F.trace_bound hs ha.2 hv hc ht ht')

end Khachiyan.Contact.JohnFrame
