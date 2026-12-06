/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Integral.IntegralKernel

/-!
# Compact integral regularization on an enclosing compact set

This is the compact-operator step in the bounded-extension approach to BV
compactness.  The domain of the original functions may be infinite
dimensional.  A fixed kernel, bounded and uniformly Lipschitz in its output
variable, sends an `L¹` ball to a relatively compact continuous-function
family.  In the convolution application the kernel is `ρ(x-y)` restricted to
an enclosing compact ball; the hypotheses below are its pointwise kernel
estimates, not a compactness or finite-approximation assumption.
-/

public section

namespace VariationalRegularization.BVCompactness.IntegralKernel

export MeasureTheory.IntegralKernel
  (regularize regularize_apply regularize_closedBall_relativelyCompact)

end VariationalRegularization.BVCompactness.IntegralKernel

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

universe u v

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.IntegralKernelCompactness
The image of a closed L¹ ball under integral regularization has compact closure in the
uniform topology on the enclosing compact output space. -/
#check (_root_.MeasureTheory.IntegralKernel.regularize_closedBall_relativelyCompact :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (hmeas : ∀ x, AEStronglyMeasurable (k x) μ) (hbound : ∀ x y, ‖k x y‖ ≤ M)
    (hlip : ∀ y, LipschitzWith L (fun x ↦ k x y)) (R : ℝ),
    IsCompact (closure
      (MeasureTheory.IntegralKernel.regularize μ k M L hmeas hbound hlip ''
        Metric.closedBall (0 : Lp ℝ 1 μ) R)))

#check (_root_.MeasureTheory.IntegralKernel.integrable :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M : ℝ≥0)
    (_ : ∀ x, AEStronglyMeasurable (k x) μ) (_ : ∀ x y, ‖k x y‖ ≤ M)
    (u : Lp ℝ 1 μ) (x : X),
    Integrable (fun y ↦ k x y * u y) μ)

#check (_root_.MeasureTheory.IntegralKernel.integral_norm_le :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M : ℝ≥0) (_ : ∀ x y, ‖k x y‖ ≤ M)
    (u : Lp ℝ 1 μ) (x : X),
    ‖∫ y, k x y * u y ∂μ‖ ≤ (M : ℝ) * ‖u‖)

#check (_root_.MeasureTheory.IntegralKernel.integral_dist_le :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (_ : ∀ x, AEStronglyMeasurable (k x) μ) (_ : ∀ x y, ‖k x y‖ ≤ M)
    (_ : ∀ y, LipschitzWith L (fun x ↦ k x y)) (u : Lp ℝ 1 μ) (x x' : X),
    dist (∫ y, k x y * u y ∂μ) (∫ y, k x' y * u y ∂μ) ≤ (L : ℝ) * ‖u‖ * dist x x')

#check (_root_.MeasureTheory.IntegralKernel.integral_lipschitz :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (_ : ∀ x, AEStronglyMeasurable (k x) μ) (_ : ∀ x y, ‖k x y‖ ≤ M)
    (_ : ∀ y, LipschitzWith L (fun x ↦ k x y)) (u : Lp ℝ 1 μ),
    LipschitzWith (L * ‖u‖₊) (fun x ↦ ∫ y, k x y * u y ∂μ))

#check (_root_.MeasureTheory.IntegralKernel.regularize :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (_ : ∀ x, AEStronglyMeasurable (k x) μ) (_ : ∀ x y, ‖k x y‖ ≤ M)
    (_ : ∀ y, LipschitzWith L (fun x ↦ k x y)) (_ : Lp ℝ 1 μ), X →ᵇ ℝ)

#check (_root_.MeasureTheory.IntegralKernel.regularize_apply :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (hmeas : ∀ x, AEStronglyMeasurable (k x) μ) (hbound : ∀ x y, ‖k x y‖ ≤ M)
    (hlip : ∀ y, LipschitzWith L (fun x ↦ k x y)) (u : Lp ℝ 1 μ) (x : X),
    MeasureTheory.IntegralKernel.regularize μ k M L hmeas hbound hlip u x =
      ∫ y, k x y * u y ∂μ)

#check (_root_.MeasureTheory.IntegralKernel.regularize_closedBall_finiteApprox :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ) (M L : ℝ≥0)
    (hmeas : ∀ x, AEStronglyMeasurable (k x) μ) (hbound : ∀ x y, ‖k x y‖ ≤ M)
    (hlip : ∀ y, LipschitzWith L (fun x ↦ k x y))
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (R : ℝ) {ε : ℝ} (_ : 0 < ε),
    ∃ t : Set (Lp ℝ 1 ν), t.Finite ∧
      ∀ u ∈ Metric.closedBall (0 : Lp ℝ 1 μ) R,
        ∃ v ∈ t,
          dist (BoundedContinuousFunction.toLp 1 ν ℝ
            (MeasureTheory.IntegralKernel.regularize μ k M L hmeas hbound hlip u)) v < ε)
