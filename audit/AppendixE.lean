import Khachiyan

/-! Check the statement, mathematical route, and axioms of Appendix E.
The geometry API is shared. Inspect proof terms rather than requiring
disjoint imports. In particular the center is defined via uniqueness. -/

open Khachiyan
open scoped ENNReal

-- Check (E.1) independently of any definition of Contact.rate or rStar.
example {n : ℕ} [NeZero n] {K : Set (V n)} (hK : IsConvexBody K) {p : V n} (hp : p ≠ 0) :
    (maxEllipsoidVolume (K ∩ centralHalfspace (johnCenter K) p)).toReal /
      (maxEllipsoidVolume K).toReal ≤
      Real.exp (1/2) / 2 * Real.exp (-(1/(36*(n : ℝ)))) :=
  appendixE_ratio hK hp

run_cmd Lean.Elab.Command.liftTermElabM do
  for (a, b) in [(`Khachiyan.t01, `Khachiyan.t01_contact),
                 (`Khachiyan.t03, `Khachiyan.t03_contact)] do
    unless ← Lean.Meta.isDefEq (← Lean.getConstInfo a).type (← Lean.getConstInfo b).type do
      throwError "Different theorem statements for {a} and {b}"
  Lean.logInfo "PASS: the contact proofs match T01 and T03."

run_cmd do
  let env ← Lean.getEnv
  let blockedModules : List Lean.Name :=
    [`Khachiyan.TwoIterates, `Khachiyan.DeterminantBound, `Khachiyan.NormalizedBound,
     `Khachiyan.Nonattainment, `Khachiyan.RankOne, `Khachiyan.TraceDerivative,
     `Khachiyan.ResolventScalar, `Khachiyan.TraceConstraint]
  let blocked : List Lean.Name :=
    [`Khachiyan.t01, `Khachiyan.t03, `Khachiyan.normalized_cut_det_bound,
     `Khachiyan.central_cut_candidate_det_le, `Khachiyan.central_cut_candidate_volume_le,
     `Khachiyan.center_cut_volume_le, `Khachiyan.john_center_cut_volume_le,
     `Khachiyan.john_center_cut_volume_le_real, `Khachiyan.john_center_cut_volume_ratio_le,
     `Khachiyan.Resolvent.trace_increment_lower_bound, `Khachiyan.Cone.volumeRatio_le_rStar,
     `Khachiyan.Cone.tendsto_volumeRatio]
  let required : List Lean.Name :=
    [`Khachiyan.Contact.exists_supporting_frame, `Khachiyan.Contact.JohnFrame.det_certificate,
     `Khachiyan.Contact.JohnFrame.height_defect, `Khachiyan.Contact.JohnFrame.gram_logdet,
     `Khachiyan.Resolvent.log_det_add_smul_outer, `Khachiyan.Contact.inverse_axis_cauchy,
     `Khachiyan.Contact.height_log_lower, `Khachiyan.Contact.gain_log_lower,
     `Khachiyan.Contact.JohnFrame.logdet_half]
  let mut pending := [`Khachiyan.appendixE_ratio]
  let mut visited : Lean.NameSet := {}
  for stage in [0, 1] do
    if stage == 1 then
      pending := [`Khachiyan.t01_contact, `Khachiyan.t03_contact, `Khachiyan.sharp_constant,
        `Khachiyan.Cone.tendsto_volumeRatio_contact, `Khachiyan.Cone.tendsto_contactMatrix_det,
        `Khachiyan.Cone.limiting_det_lt]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail
      if visited.contains name then continue
      visited := visited.insert name
      let some info := env.find? name | throwError "Missing declaration {name}"
      if blocked.contains name then throwError "Unexpected proof dependency {name}"
      if let some idx := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[idx]!
        if blockedModules.contains mod then
          throwError "Unexpected proof dependency {name} from {mod}"
      for dep in info.getUsedConstantsAsSet.toArray do
        pending := dep :: pending
    if stage == 0 then
      for name in required do
        unless visited.contains name do throwError "Missing step in (E.1): {name}"
        Lean.logInfo m!"Required proof dependency: {name}"
  Lean.logInfo "PASS: E.1 uses the contact argument and excludes the spectral upper bound."

#print axioms Khachiyan.appendixE_ratio
#print axioms Khachiyan.appendixE_volume
#print axioms Khachiyan.t01_contact
#print axioms Khachiyan.t03_contact
#print axioms Khachiyan.Cone.tendsto_contactMatrix_det
#print axioms Khachiyan.Cone.limiting_det_lt
#print axioms Khachiyan.Cone.tendsto_volumeRatio_contact
#print axioms Khachiyan.sharp_constant
