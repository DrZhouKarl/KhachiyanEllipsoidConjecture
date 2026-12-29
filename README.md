# Khachiyan's Ellipsoid Conjecture

This repository contains Lean 4 formalizations of a spectral proof and a contact proof of Khachiyan’s conjecture about the sharp dimension-independent cutting constant $\sqrt e/2$, using mathlib and actual Lebesgue volume.

For every positive-dimensional convex body, a closed halfspace through the center of its maximum-volume inscribed ellipsoid retains at most $\sqrt e/2$ of the maximum inscribed-ellipsoid volume. The constant is optimal uniformly over dimensions.

The paper is [A Spectral Proof of Khachiyan's Ellipsoid Conjecture](https://arxiv.org/abs/2609.28447)

The formalization includes existence and uniqueness of the maximal ellipsoid, affine normalization, the determinant-to-volume bridge, explicit cones proving sharpness, finite-dimensional nonattainment, the exact one-dimensional ratio, near-equality constraints, and iteration bounds for central cuts. It also contains two independent proofs of the general rank-one matrix inequality.

## Appendix E

For every $n\ge 1$, the second proof gives the explicit estimate

$$
\frac{w(K\cap H)}{w(K)}
\le \frac{\sqrt e}{2}\exp\!\left(-\frac{1}{36n}\right).
$$

[AppendixE.lean](Khachiyan/AppendixE.lean) obtains the frame from maximality and proves the bound for every feasible candidate before taking the maximum. The [module map](formalization_plan.md#appendix-e) traces each step. The [contact audit](audit/AppendixE.lean) verifies the presence of the contact argument in the proof of (E.1) and excludes the spectral upper bound. The two routes share the Euclidean geometry, the elementary rank-one determinant identity, and the cone witnesses.

## Main declarations

| Result | Lean declaration |
|---|---|
| Spectral upper bound | `Khachiyan.t01` |
| Contact necessity | `Khachiyan.Contact.exists_supporting_frame` |
| Appendix E, (E.1) | `Khachiyan.appendixE_ratio` |
| Contact upper bound and strict inequality | `Khachiyan.t01_contact`, `Khachiyan.t03_contact` |
| Choice of the contact weight | `Khachiyan.Cone.tendsto_contactMatrix_det`, `Khachiyan.Cone.limiting_det_lt` |
| Uniform optimality | `Khachiyan.sharp_constant` |
| Primary rank-one estimate | `Khachiyan.RankOne.trace_increment_lower_bound` |
| Independent resolvent proof | `Khachiyan.Resolvent.trace_increment_lower_bound` |
| Finite-dimensional nonattainment | `Khachiyan.t03` |
| Near-equality constraints | `Khachiyan.t04` |
| Iterated central cuts | `Khachiyan.t05` |

## Documentation and verification

- [Original mathematical specification and proof](proof.md).
- [Attribution for the contact lemmas](THIRD_PARTY_NOTICES.md).
- [Module and dependency map](formalization_plan.md).
- [Installation and verification guide](lean_guide.md).

The project pins Lean `v4.35.0-rc2` and mathlib commit `0a6c8e0355da0405d616f80b9f8232c4fab2cc5b`. The complete axiom audit covers 703 declarations. The independent resolvent audit covers 43 public declarations and checks both the actual import graph and transitive proof dependencies. The Appendix E audit checks eight entries, including the cone limit and sharpness, and compares the T01 and T03 statements. The verification script reruns the build and audits, accepting only `propext`, `Classical.choice`, and `Quot.sound` as foundational axioms.

All named mathematical results in the specification are formalized. This does not assert a line-by-line formalization of every calculation in the written proof; equivalent implementation choices are described in the module map.
