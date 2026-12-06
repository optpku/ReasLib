/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Sobolev
public import ReasLib.Analysis.Distribution.BoundedVariation.Complete
public import ReasLib.Analysis.Distribution.BoundedVariation.Seminorm

/-!
# Critical and endpoint BV bounds on extension domains

The critical and endpoint bounds use ambient smooth approximation after a bounded
BV extension. The same extension constant controls every function in a BV ball;
restriction back to Ω can only decrease the `eLpNorm`. No zero-trace density
statement is used.
-/

namespace VariationalRegularization

open BVCompactness

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.EmbeddingBounds
Uniform bounds at the critical exponent on BV closed balls in dimension greater than one.
-/
#check (@_root_.VariationalRegularization.BVCompactness.criticalClosedBall_exactBound :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      MeasureTheory.eLpNorm u.toL1 (criticalExponent d) (domainMeasure Ω) ≤ ENNReal.ofReal C)

#check (@_root_.VariationalRegularization.BVCompactness.endpointClosedBall_eLpNormBound :
  ∀
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (R : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      MeasureTheory.eLpNorm u.toL1 ⊤ (domainMeasure Ω) ≤ ENNReal.ofReal C)

#check (@_root_.VariationalRegularization.BVCompactness.endpointClosedBall_aeBound :
  ∀
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω] (R : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      ∀ᵐ x ∂domainMeasure Ω, ‖u.toL1 x‖ ≤ C)

#check (@_root_.VariationalRegularization.BVCompactness.criticalExponentEstimate :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω),
    MeasureTheory.MemLp u.toL1 (criticalExponent d) (domainMeasure Ω))

#check (@_root_.VariationalRegularization.BVCompactness.endpointExponentEstimate :
  ∀
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω),
    MeasureTheory.MemLp u.toL1 ⊤ (domainMeasure Ω))

end VariationalRegularization
