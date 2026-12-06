/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Compactness
public import ReasLib.Analysis.Distribution.BoundedVariation.WeakCompactness

/-!
# BV compactness (Theorem 8.16)

This file records the atomic source-facing clauses of Theorem 8.16 on the
canonical `BVCompactness` surface: subcritical `Lᵖ(Ω)` relative compactness,
finite-critical weak relative compactness for `1 < d`, and the one-dimensional
weak-* `L∞(Ω)` endpoint obtained from the source convention
`d / (d - 1) = ∞` when `d = 1`, viewed through the canonical pairing with
`L¹(Ω)`.

The BV embeddings and compactness clauses assume `HasBoundedBVExtension Ω`
in addition to boundedness and finite measure. This is the analytic extension
property available on bounded Lipschitz domains; boundedness of an arbitrary
open set alone does not suffice. It supplies a continuous linear ambient BV
extension with uniformly compact support, not a compactness assumption.
-/

public section

open scoped ENNReal

namespace VariationalRegularization.BVCompactness

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16
Theorem 8.16 (1). Under the standing finite-measure hypothesis on
`domainMeasure Ω` and the bounded BV extension hypothesis, a BV-bounded family
on bounded `Ω` is relatively compact in
`Lᵖ(Ω)` for every exponent `p` with `1 ≤ p < criticalExponent d`. -/
#check (@_root_.VariationalRegularization.BVCompactness.isCompact_closure_subcriticalLpImage :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (_hS : IsBVBounded (BV.toL1 '' S))
    (hp : p < criticalExponent d),
    IsCompact (closure (subcriticalLpImage hd hΩ hp S)))

/- Theorem 8.16 (2). Under the standing finite-measure hypothesis on
`domainMeasure Ω` and the bounded BV extension hypothesis, if `1 < d` then a
BV-bounded family on bounded `Ω` is weakly
relatively compact in `L^(criticalExponent d)(Ω)`. -/
#check (@_root_.VariationalRegularization.BVCompactness.isCompact_closure_criticalWeakImage :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (_hS : IsBVBounded (BV.toL1 '' S)),
    IsCompact (closure (criticalWeakImage h1d hΩ S)))

/- Theorem 8.16 (3). When `d = 1`, the source convention
`d / (d - 1) = ∞` yields weak-* relative compactness in `L∞(Ω)` for a
BV-bounded family on bounded `Ω` with `HasBoundedBVExtension Ω`, expressed on
the canonical `L¹(Ω)` predual surface. -/
#check (@_root_.VariationalRegularization.BVCompactness.isCompact_closure_endpointWeakStarImage :
  ∀ {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (_hS : IsBVBounded (BV.toL1 '' S)),
    IsCompact (closure (endpointWeakStarImage hΩ S)))

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- A BV-bounded family on a bounded, finite-measure BV extension domain has
compact closure in Lᵖ at each strictly subcritical exponent `p ≥ 1`. -/
theorem subcriticalLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (hS : IsBVBounded (BV.toL1 '' S))
    (hp : p < criticalExponent d) :
    IsCompact (closure (subcriticalLpImage hd hΩ hp S)) := by
  exact isCompact_closure_subcriticalLpImage hd hΩ S hS hp

end VariationalRegularization.BVCompactness
