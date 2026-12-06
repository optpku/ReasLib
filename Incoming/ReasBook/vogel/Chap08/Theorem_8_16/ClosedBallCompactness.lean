/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.WeakCompactness
public import ReasLib.MeasureTheory.Function.LpPairing

/-!
# Critical Lᵖ closed balls in Vogel

The checks record weak compactness of the closure of critical norm closed balls
and weak-star compactness of the closure of their Hölder pairing images.
-/

public section

open scoped ENNReal

namespace VariationalRegularization.BVCompactness

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.ClosedBallCompactness
On a finite-measure domain in dimension greater than one, the weak closure of
each zero-centered critical Lᵖ norm closed ball is compact.
-/
#check (@_root_.VariationalRegularization.BVCompactness.isCompact_closure_weakImage_criticalLp_closedBall :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (C : ℝ),
    IsCompact
      (closure
        (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)))

#check (@_root_.VariationalRegularization.BVCompactness.isBounded_preimage_criticalLp_closedBall :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (C : ℝ),
    Bornology.IsBounded
      (((toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) ⁻¹'
        (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) : Set
          (criticalLpSpace Ω (Nat.le_of_lt h1d))))

#check (@_root_.VariationalRegularization.BVCompactness.isClosed_weakImage_criticalLp_closedBall :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (C : ℝ),
    IsClosed
      (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C))

#check (@_root_.VariationalRegularization.BVCompactness.criticalExponent_toReal_holderConjugate :
  ∀ {d : ℕ}
    (h1d : 1 < d),
    ((d : ENNReal).toReal).HolderConjugate ((criticalExponent d).toReal))

#check (@_root_.VariationalRegularization.BVCompactness.criticalExponent_holderConjugate :
  ∀ {d : ℕ}
    (h1d : 1 < d),
    (criticalExponent d).HolderConjugate (d : ENNReal))

#check (@_root_.VariationalRegularization.BVCompactness.isClosed_range_criticalLp_bidual :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d),
    IsClosed
      (Set.range
        (NormedSpace.inclusionInDoubleDualWeak ℝ
          (criticalLpSpace Ω (Nat.le_of_lt h1d)))))

section

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
  (h1d : 1 < d) (C : ℝ)

#check (_root_.VariationalRegularization.BVCompactness.closure_criticalLp_bidual_image_subset_range h1d
    (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
      Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) :
  closure
        (NormedSpace.inclusionInDoubleDualWeak ℝ
            (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
            Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) ⊆
      Set.range
        (NormedSpace.inclusionInDoubleDualWeak ℝ
          (criticalLpSpace Ω (Nat.le_of_lt h1d))))

variable (hd : 1 ≤ d)
  [Fact (1 ≤ (d : ENNReal))] [Fact (1 ≤ criticalExponent d)]
  [(criticalExponent d).HolderConjugate (d : ENNReal)]

#check (_root_.ContinuousLinearMap.norm_mul_lpPairing_le (domainMeasure Ω) (criticalExponent d) (d : ENNReal) :
  ∀ f : criticalLpSpace Ω hd,
    ‖((ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (domainMeasure Ω) (criticalExponent d) (d : ENNReal) f)‖ ≤ ‖f‖)

#check (_root_.MeasureTheory.Lp.mulLpPairing_image_closedBall_subset (domainMeasure Ω) (criticalExponent d) (d : ENNReal) C :
  (fun f : criticalLpSpace Ω hd ↦
      StrongDual.toWeakDual
        (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
          (domainMeasure Ω) (criticalExponent d) (d : ENNReal) f))) ''
      Metric.closedBall (0 : criticalLpSpace Ω hd) C
      ⊆ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall
          (0 : StrongDual ℝ (MeasureTheory.Lp ℝ (d : ENNReal) (domainMeasure Ω))) C)

#check (_root_.MeasureTheory.Lp.isCompact_closure_mulLpPairing_image_closedBall (domainMeasure Ω) (criticalExponent d) (d : ENNReal) C :
  IsCompact
      (closure
        ((fun f : criticalLpSpace Ω (Nat.le_of_lt h1d) ↦
          StrongDual.toWeakDual
            (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
              (domainMeasure Ω) (criticalExponent d) (d : ENNReal) f))) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)))

#check (_root_.MeasureTheory.Lp.weakMulPairing (domainMeasure Ω) (criticalExponent d) (d : ENNReal) :
  WeakSpace ℝ (criticalLpSpace Ω hd) →
      WeakDual ℝ (MeasureTheory.Lp ℝ (d : ENNReal) (domainMeasure Ω)))

#check (_root_.MeasureTheory.Lp.weakMulPairing_image_toWeakSpace (domainMeasure Ω) (criticalExponent d) (d : ENNReal)
    (Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) :
  MeasureTheory.Lp.weakMulPairing (domainMeasure Ω) (criticalExponent d) (d : ENNReal) ''
        (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) =
      (fun f : criticalLpSpace Ω (Nat.le_of_lt h1d) ↦
        StrongDual.toWeakDual
          (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
            (domainMeasure Ω) (criticalExponent d) (d : ENNReal) f))) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)

end

end VariationalRegularization.BVCompactness
