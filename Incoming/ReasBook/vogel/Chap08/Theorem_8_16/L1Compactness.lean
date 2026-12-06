/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.Distribution.BoundedVariation.Compactness
public import ReasLib.Topology.MetricSpace.TotallyBounded

/-!
# L¹ compactness in Vogel

The checks record compact approximation in a pseudometric space and the four
`L¹` compactness statements for BV closed balls. A bounded ambient extension and
the BV translation estimate give uniform mollification error. Arzelà–Ascoli
supplies finite nets for the fixed mollification.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace VariationalRegularization.BVCompactness

#check (@_root_.Metric.totallyBounded_of_compactApproximation :
  ∀ {α : Type*}
    [PseudoMetricSpace α]
    {s : Set α}
    (_happrox :
      ∀ ε > 0, ∃ K : Set α, IsCompact K ∧ ∀ ⦃x : α⦄, x ∈ s → ∃ y ∈ K, dist x y < ε),
    TotallyBounded s)

#check (@_root_.VariationalRegularization.BV.exists_finite_toL1_closedBall_net :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ),
    ∀ ε > 0,
      ∃ t : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
        t.Finite ∧
        ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
          ∃ v ∈ t, dist u.toL1 v < ε)

#check (@_root_.VariationalRegularization.BV.exists_compact_toL1_closedBall_approx :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ),
    ∀ ε > 0,
      ∃ K : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
        IsCompact K ∧
        ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
          ∃ v ∈ K, dist u.toL1 v < ε)

#check (@_root_.VariationalRegularization.BV.totallyBounded_toL1_closedBall :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ),
    TotallyBounded (BV.toL1 '' Metric.closedBall (0 : BV Ω) R))

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.L1Compactness
The `L¹` image of a BV closed ball has compact closure on a bounded BV extension domain.
-/
#check (@_root_.VariationalRegularization.BV.isCompact_closure_toL1_closedBall :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ),
    IsCompact (closure (BV.toL1 '' Metric.closedBall (0 : BV Ω) R)))

variable {d : ℕ}

/-- The image of a BV closed ball in `L¹(Ω)` is totally bounded on a bounded
BV extension domain. -/
lemma toL1ClosedBall_totallyBounded
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ) :
    TotallyBounded (BV.toL1 '' Metric.closedBall (0 : BV Ω) R) :=
  _root_.VariationalRegularization.BV.totallyBounded_toL1_closedBall hΩ R

end VariationalRegularization.BVCompactness
