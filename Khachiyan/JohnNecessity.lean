/-
Adapted from DrZhouKarl/SharpContractionCutJohnEllipsoid at
c680a017310bdb7a19bc8e087145d4658f1b980f. Copyright (c) 2026 Zhou Longfei.
See THIRD_PARTY_NOTICES.md for the MIT license and source map.
-/
import Khachiyan.JohnPerturbation
import Khachiyan.ContactFrame
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Contact necessity for an arbitrary convex body (E.2) -/

noncomputable section
open scoped RealInnerProductSpace BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Set
namespace Khachiyan.Contact

section CompactConvexHull
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def combinationDomain (C : Set E) (k : ℕ) : Set ((Fin k → ℝ) × (Fin k → E)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∑ i, p.1 i) = 1 ∧ ∀ i, p.2 i ∈ C}

def combinationMap (k : ℕ) (p : (Fin k → ℝ) × (Fin k → E)) : E := ∑ i, p.1 i • p.2 i

omit [FiniteDimensional ℝ E] in
theorem combinationMap_continuous (k : ℕ) : Continuous (combinationMap (E := E) k) := by
  unfold combinationMap
  fun_prop

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem combinationDomain_isCompact {C : Set E} (hC : IsCompact C) (k : ℕ) :
    IsCompact (combinationDomain C k) := by
  let S := {w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1}
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : Fin k → ℝ) ∩ {w : Fin k → ℝ | ∑ i, w i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  have hs : IsCompact S := by
    refine (isCompact_Icc : IsCompact (Icc (0 : Fin k → ℝ) 1)).of_isClosed_subset hc ?_
    intro w hw
    refine ⟨hw.1, fun i => ?_⟩
    exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  have he : combinationDomain C k = S ×ˢ {z : Fin k → E | ∀ i, z i ∈ C} := by
    ext p
    simp [combinationDomain, S, and_assoc]
  rw [he]
  exact hs.prod (isCompact_pi_infinite (fun _ => hC))

omit [FiniteDimensional ℝ E] in
theorem combination_mem_convexHull {C : Set E} {k : ℕ}
    {p : (Fin k → ℝ) × (Fin k → E)} (hp : p ∈ combinationDomain C k) :
    combinationMap k p ∈ convexHull ℝ C := by
  exact (convex_convexHull ℝ C).sum_mem (fun i _ => hp.1 i) hp.2.1
    (fun i _ => subset_convexHull ℝ C (hp.2.2 i))

theorem convexHull_mem_bounded_combination {C : Set E} {x : E} (hx : x ∈ convexHull ℝ C) :
    ∃ k : Fin (Module.finrank ℝ E+2),
      x ∈ combinationMap (E := E) k.val '' combinationDomain C k.val := by
  classical
  obtain ⟨ι, hi, z, w, hz, hai, hw, hsum, hcombo⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let := hi
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E+1 :=
    hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let k : Fin (Module.finrank ℝ E+2) := ⟨Fintype.card ι, by omega⟩
  let e : Fin k.val ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨k, ((w ∘ e), (z ∘ e)), ?_, ?_⟩
  · refine ⟨fun i => (hw (e i)).le, ?_, fun i => hz ⟨e i, rfl⟩⟩
    exact (e.sum_comp w).trans hsum
  · exact (e.sum_comp (fun i => w i • z i)).trans hcombo

theorem compact_convexHull {C : Set E} (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  have he : convexHull ℝ C = ⋃ k : Fin (Module.finrank ℝ E+2),
      combinationMap (E := E) k.val '' combinationDomain C k.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := convexHull_mem_bounded_combination hx
      exact mem_iUnion.mpr ⟨k, hk⟩
    · intro hx
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.mp hx
      exact combination_mem_convexHull hp
  rw [he]
  exact isCompact_iUnion (fun k =>
    (combinationDomain_isCompact hC k.val).image (combinationMap_continuous k.val))

end CompactConvexHull

section ContactMoments
variable {n : ℕ}

abbrev MomentSpace (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ (Fin n × Fin n))

def contactAtom (u : V n) : MomentSpace n :=
  WithLp.toLp 2 (Sum.elim (fun i => u i) (fun ij => u ij.1*u ij.2))

def targetMoment (n : ℕ) : MomentSpace n :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun ij => (1 : MatR n) ij.1 ij.2/(n : ℝ)))

def vectorCoefficient (z : MomentSpace n) : V n := WithLp.toLp 2 (fun i => z (Sum.inl i))
def matrixCoefficient (z : MomentSpace n) : MatR n := fun i j => z (Sum.inr (i, j))
def symmetricCoefficient (z : MomentSpace n) : MatR n :=
  (1/2 : ℝ) • (matrixCoefficient z+(matrixCoefficient z)ᵀ)
def separatingShape (z : MomentSpace n) (c : ℝ) : MatR n :=
  symmetricCoefficient z-c • 1

@[simp] theorem contactAtom_inl (u : V n) (i : Fin n) : contactAtom u (Sum.inl i) = u i := rfl
@[simp] theorem contactAtom_inr (u : V n) (i j : Fin n) :
    contactAtom u (Sum.inr (i, j)) = u i*u j := rfl
@[simp] theorem targetMoment_inl (i : Fin n) : targetMoment n (Sum.inl i) = 0 := rfl
@[simp] theorem targetMoment_inr (i j : Fin n) :
    targetMoment n (Sum.inr (i, j)) = (1 : MatR n) i j/(n : ℝ) := rfl

theorem moment_inner (x y : MomentSpace n) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem contactAtom_continuous : Continuous (contactAtom (n := n)) := by
  unfold contactAtom
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ (Fin n × Fin n) => ℝ)).comp
  apply continuous_pi
  intro i
  cases i with
  | inl j =>
    change Continuous (fun u : V n => u j)
    fun_prop
  | inr ij =>
    change Continuous (fun u : V n => u ij.1*u ij.2)
    fun_prop

theorem contactAtoms_isCompact {K : Set (V n)} (hball : unitBall n ⊆ K) :
    IsCompact (contactAtom '' contacts K) :=
  (contacts_isCompact hball).image contactAtom_continuous

theorem atom_pairing (z : MomentSpace n) (u : V n) :
    ⟪z, contactAtom u⟫ = ⟪vectorCoefficient z, u⟫+
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCoefficient z) u⟫ := by
  rw [moment_inner, Khachiyan.inner_eq_dotProduct, Khachiyan.inner_matrix_action]
  simp only [contactAtom, vectorCoefficient, matrixCoefficient, WithLp.ofLp_toLp,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.mulVec, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change z (Sum.inr (i, j))*(u i*u j) = u i*(z (Sum.inr (i, j))*u j)
  ring

theorem target_pairing (z : MomentSpace n) :
    ⟪z, targetMoment n⟫ = (matrixCoefficient z).trace/(n : ℝ) := by
  rw [moment_inner]
  unfold dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [targetMoment_inl, targetMoment_inr, mul_zero, Finset.sum_const_zero, zero_add]
  have ht (i j : Fin n) : z (Sum.inr (i, j))*((1 : MatR n) i j/(n : ℝ)) =
      if j = i then z (Sum.inr (i, i))/(n : ℝ) else 0 := by
    by_cases h : j = i
    · subst j; simp [div_eq_mul_inv]
    · simp [h, Ne.symm h]
  simp_rw [ht]
  simp [matrixCoefficient, Matrix.trace, Finset.sum_div]

theorem symmetricCoefficient_quadratic (z : MomentSpace n) (u : V n) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricCoefficient z) u⟫ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCoefficient z) u⟫ := by
  have ho : (outer u)ᵀ = outer u := by
    ext i j
    simp only [Matrix.transpose_apply, Khachiyan.outer_apply]
    ring
  have ht : ((matrixCoefficient z)ᵀ * outer u).trace = (matrixCoefficient z * outer u).trace := by
    calc
      _ = ((outer u * matrixCoefficient z)ᵀ).trace := by rw [Matrix.transpose_mul, ho]
      _ = (outer u * matrixCoefficient z).trace := Matrix.trace_transpose _
      _ = _ := Matrix.trace_mul_comm _ _
  have hcross (A : MatR n) : (A * outer u).trace =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫ := trace_action_outer A u
  rw [← hcross, symmetricCoefficient, Matrix.smul_mul, Matrix.add_mul,
    Matrix.trace_smul, Matrix.trace_add, ht, hcross]
  simp only [smul_eq_mul]
  ring

theorem separatingShape_symmetric (z : MomentSpace n) (c : ℝ) : (separatingShape z c).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [separatingShape, symmetricCoefficient, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j; ring
  · simp only [hij, Ne.symm hij, ite_false]
    ring

theorem separatingShape_contact_pairing (z : MomentSpace n) (c : ℝ) (u : V n)
    (hu : ‖u‖ = 1) : perturbSlope (vectorCoefficient z) (separatingShape z c) u =
      ⟪z, contactAtom u⟫-c := by
  have hshape : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (separatingShape z c) u⟫ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricCoefficient z) u⟫-c*‖u‖^2 := by
    have hs : u.ofLp ⬝ᵥ u.ofLp = ‖u‖^2 := by
      rw [← Khachiyan.inner_eq_dotProduct u u, real_inner_self_eq_norm_sq]
    simp only [Khachiyan.inner_matrix_action, separatingShape, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hs, smul_eq_mul]
  unfold perturbSlope
  rw [hshape, symmetricCoefficient_quadratic, atom_pairing, hu, one_pow, mul_one]
  ring

theorem separatingShape_trace (z : MomentSpace n) (c : ℝ) :
    (separatingShape z c).trace = (matrixCoefficient z).trace-(n : ℝ)*c := by
  simp only [separatingShape, symmetricCoefficient, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

theorem separatingShape_trace_positive {n : ℕ} (hn : 1 ≤ n) (z : MomentSpace n)
    (c : ℝ) (hc : c < ⟪z, targetMoment n⟫) : 0 < (separatingShape z c).trace := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [target_pairing] at hc
  have hmul := (lt_div_iff₀ hp).mp hc
  rw [separatingShape_trace]
  nlinarith

end ContactMoments

section Necessity
variable {n : ℕ}

theorem target_in_contact_hull (hn : 1 ≤ n) {K : Set (V n)} (hK : IsConvexBody K)
    (hmax : IsJohnNormalized K) : targetMoment n ∈ convexHull ℝ (contactAtom '' contacts K) := by
  by_contra hout
  have hcomp := compact_convexHull (contactAtoms_isCompact hmax.unitBall_subset)
  obtain ⟨f, c, hc, htarget⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (contactAtom '' contacts K)) hcomp.isClosed hout
  let z : MomentSpace n := (InnerProductSpace.toDual ℝ (MomentSpace n)).symm f
  have hz (x : MomentSpace n) : ⟪z, x⟫ = f x := InnerProductSpace.toDual_symm_apply
  have htrace : 0 < (separatingShape z c).trace :=
    separatingShape_trace_positive hn z c (by rw [hz]; exact htarget)
  have hdir : ∀ u ∈ contacts K, perturbSlope (vectorCoefficient z) (separatingShape z c) u < 0 := by
    intro u hu
    rw [separatingShape_contact_pairing z c u hu.1]
    have h := hc (contactAtom u) (subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
    rw [← hz] at h
    linarith
  exact no_strict_contact_improver hK hmax (vectorCoefficient z) (separatingShape z c)
    (separatingShape_symmetric z c) htrace hdir

theorem exists_supporting_frame (hn : 1 ≤ n) {K : Set (V n)} (hK : IsConvexBody K)
    (hmax : IsJohnNormalized K) : ∃ N : ℕ, ∃ F : JohnFrame n N, F.Supports K := by
  classical
  obtain ⟨ι, hi, z, w, hz, _hai, hw, _hsum, hcombo⟩ :=
    eq_pos_convex_span_of_mem_convexHull (target_in_contact_hull hn hK hmax)
  let := hi
  have hzi : ∀ i : ι, ∃ u : V n, u ∈ contacts K ∧ contactAtom u = z i :=
    fun i => hz ⟨i, rfl⟩
  choose u hu hatom using hzi
  have hraw : ∑ i, w i • contactAtom (u i) = targetMoment n := by
    simpa only [hatom] using hcombo
  have hfirst (j : Fin n) : ∑ i, w i*u i j = 0 := by
    have h := congrArg (fun p : MomentSpace n => p.ofLp (Sum.inl j)) hraw
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    change (∑ i, w i*u i j) = 0 at h
    exact h
  have hsecond (j k : Fin n) : ∑ i, w i*(u i j*u i k) = (1 : MatR n) j k/(n : ℝ) := by
    have h := congrArg (fun p : MomentSpace n => p.ofLp (Sum.inr (j, k))) hraw
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    change (∑ i, w i*(u i j*u i k)) = (1 : MatR n) j k/(n : ℝ) at h
    exact h
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : ∑ i : Fin N, ((n : ℝ)*w (e i)) • u (e i) = 0 := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc
      _ = (n : ℝ)*∑ i : Fin N, w (e i)*u (e i) j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = (n : ℝ)*∑ i : ι, w i*u i j :=
        congrArg (fun x : ℝ => (n : ℝ)*x) (e.sum_comp (fun i : ι => w i*u i j))
      _ = 0 := by rw [hfirst, mul_zero]
  have hm0 : ∑ i : Fin N, ((n : ℝ)*w (e i)) • outer (u (e i)) = 1 := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Khachiyan.outer_apply, smul_eq_mul]
    calc
      _ = (n : ℝ)*∑ i : Fin N, w (e i)*(u (e i) j*u (e i) k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = (n : ℝ)*∑ i : ι, w i*(u i j*u i k) :=
        congrArg (fun x : ℝ => (n : ℝ)*x) (e.sum_comp (fun i : ι => w i*(u i j*u i k)))
      _ = (1 : MatR n) j k := by rw [hsecond]; field_simp [hnpos.ne']
  let F : JohnFrame n N := {
    contact := fun i => u (e i)
    weight := fun i => (n : ℝ)*w (e i)
    contact_unit := fun i => (hu (e i)).1
    weight_pos := fun i => mul_pos hnpos (hw (e i))
    first_moment := hv0
    second_moment := hm0 }
  exact ⟨N, F, fun i x hx => (hu (e i)).2 x hx⟩

end Necessity

end Khachiyan.Contact
