# Formal statements and module map

The original mathematical specification is [proof.md](proof.md). The contact proof is mapped below. Setup and verification
commands are in [lean_guide.md](lean_guide.md). The root `Khachiyan.lean` imports
the complete theorem chain and the independent resolvent proof.

## Representation and scope

- Geometry uses `EuclideanSpace ℝ (Fin n)` and its Euclidean norm.
- Real matrices use `Matrix (Fin n) (Fin n) ℝ`; `MatrixOrder` gives Loewner order.
- Positive definiteness is `Matrix.PosDef`. Fractional powers use `CFC.rpow`.
- Ellipsoid volume is actual Lebesgue volume. Positivity and finiteness are proved
  before converting extended-real measures or dividing by volume.
- The geometric result covers every positive dimension, compact convex bodies
  with nonempty interior, exact maximal ellipsoids, and proper central halfspaces.

## Completed modules

| Specification node | Module or modules |
|---|---|
| B01: definitions and bridges | `Basic` |
| S01: sharp scalar envelope and weighted certificate | `ScalarBounds` |
| M01: spectral formulas and minimum eigenvalue | `MatrixBridge` |
| M02: order, inverse, and fractional powers | `MatrixPowers`, `PowerIntegral` |
| M03: trace derivative along self-adjoint directions | `TraceDerivative` |
| M04: general rank-one estimate and equality case | `RankOne` |
| M05: diminishing increments and PSD strong subadditivity | `DiminishingIncrements` |
| G01S: support functions, separation, affine shapes | `EllipsoidGeometry` |
| G01V: determinant-to-Lebesgue-volume bridge | `VolumeBridge` |
| G02: intermediate ellipsoid | `IntermediateEllipsoid` |
| G03: maximal-ellipsoid existence and uniqueness | `JohnExistence`, `JohnUniqueness` |
| G04: normalization, center exclusion, central cuts | `Normalization` |
| G05: trace constraint from actual maximality | `TraceConstraint` |
| R01: two iterations and spectral constraints | `TwoIterates` |
| R02: determinant bounds | `DeterminantBound` |
| N01: normalized determinant bound | `NormalizedBound` |
| T01: actual geometric upper bound | `GeometricBound` |
| C01: finite contact certificate | `ContactCertificate` |
| C02: explicit cone family | `ConeGeometry` |
| C03 and T02: volume-ratio limit and uniform optimality | `ConeLimit`, `Sharpness` |
| T03: nonattainment and exact one-dimensional ratio | `Nonattainment`, `OneDimensional` |
| T04: near-equality semiaxis constraints | `NearEquality` |
| T05: exact central-cut iterations | `CutIterations` |
| D01, A01, M04R: independent resolvent proof | `ResolventScalar`, `Resolvent` |

`Main` imports the geometric bound, sharpness, and named additional conclusions.
`Smoke` and `MathlibProbe` supply elementary checks and concrete interfaces;
they remain part of the root and full audit.

## Appendix E

The proof in [AppendixE.lean](Khachiyan/AppendixE.lean) works in every positive dimension with the same $w$, body and closed halfspace as T01. The old API uses an inward normal $p$. In John coordinates the outward normal is $v=-Sp/\|Sp\|$, where $S$ is the original positive definite shape.

| Step | Lean source and declaration |
| --- | --- |
| (E.2) Contact necessity | [JohnPerturbation](Khachiyan/JohnPerturbation.lean) and [JohnNecessity](Khachiyan/JohnNecessity.lean), `Contact.exists_supporting_frame` |
| (E.3) Third-moment defect | [ContactBound](Khachiyan/ContactBound.lean), `JohnFrame.height_defect`, `third_lower` |
| (E.4) Trace and determinant | [ContactFrame](Khachiyan/ContactFrame.lean) and [ContactWeights](Khachiyan/ContactWeights.lean), `balance`, `trace_bound`, `det_certificate` |
| (E.5) Jensen and the rank-one update | [ContactMatrix](Khachiyan/ContactMatrix.lean), `gram_logdet`, `inverse_axis_cauchy`, [Resolvent](Khachiyan/Resolvent.lean), `log_det_add_smul_outer`, and `logdet_reduction` |
| (E.6) Logarithmic improvement | [ContactScalar](Khachiyan/ContactScalar.lean), `height_log_lower`, `gain_log_lower`, and [ContactBound](Khachiyan/ContactBound.lean), `logdet_half` |
| (E.1) Candidate and optimal volume ratios | [AppendixE](Khachiyan/AppendixE.lean), `Contact.candidate_ratio_le`, `appendixE_ratio`, `appendixE_volume` |
| Uniform and strict consequences | `t01_contact` and `t03_contact`, with identical statements to T01 and T03 |
| Choice of weight and uniform sharpness | [ContactCone](Khachiyan/ContactCone.lean), `contactMatrix_det`, `tendsto_contactMatrix_det`, `limiting_det_lt`, `tendsto_volumeRatio_contact`, and the existing `sharp_constant` |

The moment hull is compact by a finite Carathéodory representation. Separation from the normalized target would give a uniformly feasible perturbation of the unit ball with positive trace, contradicting maximality. This proves necessity without a contact hypothesis. For the trace bound Lean tests the feasible point $a+Au$ at each unit normal $u$.

For the scalar loss, Lean differentiates the explicit primitive of the integrand error on $[0,1/2]$. The gain uses $1-x^{-1}\le\log x$ at $x=3(3-T)/(4(2-T))$. These estimates leave $(1+T)(1/12-1/18)\ge 1/(36n)$. The logarithm is used only after proving positivity. The dimensional correction gives strictness for $n=1$ as well. The exact ratio in that dimension remains the separate one-dimensional theorem.

The [audit](audit/AppendixE.lean) checks proof dependencies, since the shared normalization and center definitions load parts of both routes. The implementation reuses the elementary log-determinant update from the resolvent file. Both fractional-power trace estimates are excluded. Source attribution for the adapted contact lemmas is recorded in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

## Independent rank-one proofs

The primary route combines M02 operator order with the M03 trace derivative.
The derivative is taken along self-adjoint directions and does not differentiate
an eigenbasis varying with the matrix. `RankOne` proves the general inequality,
its equality case, and an attaining direction.

The independent route imports `Basic`, `MatrixBridge`, `MatrixPowers`,
`PowerIntegral`, `ResolventScalar`, and `Resolvent` only among project modules.
For positive scalars it proves

$$
|\log(s+x)-\log(s+y)|\le\frac{|x-y|}{s+\min(x,y)}.
$$

This bound gives absolute integrability and the two endpoint limits. Scalar
integration by parts, followed by finite sums in two fixed eigenbases, gives
the matrix log-resolvent integral. The determinant lemma identifies its rank-one
integrand. Inverse antitonicity and

$$
\alpha^2 I\preceq A^2,\qquad M+sI\preceq\frac{m+s}{\alpha^2}A^2
$$

give the required resolvent quadratic lower bound. The evaluated scalar integral
and logarithm monotonicity yield M04R for arbitrary unit directions and
noncommuting matrices. The resulting hypotheses and conclusion agree with M04.

The independent audit checks actual imports and transitive theorem types and
proof terms, in addition to printing axioms. The existing equality-case theorem
is retained in `RankOne` as a separate result.

## Verification boundary

All named nodes above are formalized. Some calculations use equivalent
implementations: for example, S01 uses normalized exponential convexity in place
of a Hessian computation, and the resolvent integral is assembled from scalar
integration by parts in fixed eigenbases. No theorem is weakened by these choices.

Lean checks the stated propositions. The specification and module map make the
intended mathematical interpretation reviewable; the claim is coverage of the
named statements rather than a line-by-line transcription of every calculation.
