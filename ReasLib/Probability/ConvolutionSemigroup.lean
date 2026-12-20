/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Convolution
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Convolution semigroups

A convolution semigroup assigns a probability measure to each time, with
addition of times corresponding to convolution. Positive integer multiples
of a time give convolution powers, and subdivision of real time gives
convolution roots. The module also defines semigroups with a Dirac law at
time zero, weak continuity at zero, and nonnegative real marginals. For
nonnegative marginals, each upper-tail probability is nondecreasing in
time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open Filter MeasureTheory
open scoped MeasureTheory Topology

universe u v

section Semigroup

variable {I : Type v} [AddSemigroup I]
variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- A family of probability measures indexed by an additive semigroup of times
is a convolution semigroup if the law at time `s + t` is the additive convolution of the laws at
times `s` and `t`. -/
class IsConvolutionSemigroup (ν : I → ProbabilityMeasure E) : Prop where
  /-- The semigroup law is given by the canonical probability-measure convolution. -/
  convolution_eq :
    ∀ s t : I, ν (s + t) = ν s * ν t

namespace IsConvolutionSemigroup

variable {ν : I → ProbabilityMeasure E}

/-- Coercing the convolution-semigroup law to measures recovers the usual additive convolution
identity for the underlying measures. -/
@[simp] theorem convolution_eq_toMeasure [hν : IsConvolutionSemigroup ν] (s t : I) :
    (ν (s + t) : Measure E) = (ν s : Measure E) ∗ (ν t : Measure E) := by
  simpa only [ProbabilityMeasure.toMeasure_mul] using
    congrArg (fun μ : ProbabilityMeasure E ↦ (μ : Measure E)) (hν.convolution_eq s t)

end IsConvolutionSemigroup

end Semigroup

namespace IsConvolutionSemigroup

variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- At a positive integral multiple of a time, the marginal of a convolution semigroup is the
corresponding convolution power of the marginal at that time. -/
theorem nsmul_eq_pow {I : Type v} [AddMonoid I] {ν : I → ProbabilityMeasure E}
    [hν : IsConvolutionSemigroup ν] (s : I) (n : ℕ+) :
    ν ((n : ℕ) • s) = ν s ^ (n : ℕ) := by
  refine PNat.recOn n ?_ ?_
  · simp
  · intro k hk
    change ν (((k : ℕ) + 1) • s) = ν s ^ ((k : ℕ) + 1)
    rw [succ_nsmul, hν.convolution_eq, hk, pow_succ]

/-- For each positive integer `n`, the marginal at `t / n` is an exact `n`th convolution
root of the marginal at `t`. -/
theorem pow_div_eq {ν : NNReal → ProbabilityMeasure E} [IsConvolutionSemigroup ν]
    (t : NNReal) (n : ℕ+) :
    ν (t / (n : NNReal)) ^ (n : ℕ) = ν t := by
  rw [← nsmul_eq_pow (t / (n : NNReal)) n]
  rw [show ((n : ℕ) • (t / (n : NNReal))) = t by
    rw [nsmul_eq_mul]
    field_simp [show (n : NNReal) ≠ 0 by exact_mod_cast n.ne_zero]]

end IsConvolutionSemigroup

section WithZero

variable {I : Type v} [AddMonoid I]
variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- A convolution semigroup with zero starts at the Dirac probability measure at `0`. -/
class IsConvolutionSemigroupWithZero (ν : I → ProbabilityMeasure E) : Prop
    extends IsConvolutionSemigroup ν where
  /-- The time-zero law is the unit for probability-measure convolution. -/
  zero_eq : ν 0 = 1

namespace IsConvolutionSemigroupWithZero

variable {ν : I → ProbabilityMeasure E}

/-- The time-zero law of a convolution semigroup with zero is the Dirac probability measure at
`0`. -/
@[simp] theorem zero_eq_diracProba [hν : IsConvolutionSemigroupWithZero ν] :
    ν 0 = diracProba (0 : E) := by
  simpa only [ProbabilityMeasure.one_eq_diracProba] using hν.zero_eq

end IsConvolutionSemigroupWithZero

end WithZero

section Continuous

variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
variable [TopologicalSpace E] [OpensMeasurableSpace E]

/-- A convolution semigroup on `[0, ∞)` is continuous if it converges weakly to the Dirac mass at
`0` as `t → 0`. -/
class IsContinuousConvolutionSemigroup (ν : NNReal → ProbabilityMeasure E) : Prop
    extends IsConvolutionSemigroup ν where
  /-- The limit at the origin in the weak topology on probability measures. -/
  tendsto_zero : Tendsto ν (𝓝 (0 : NNReal)) (𝓝 (diracProba (0 : E)))

namespace IsContinuousConvolutionSemigroup

variable {ν : NNReal → ProbabilityMeasure E}
variable [T2Space (ProbabilityMeasure E)]

/-- In a Hausdorff probability-measure topology, a continuous convolution semigroup has the
Dirac probability measure at `0` as its time-zero law. -/
@[simp] theorem zero_eq_diracProba [hν : IsContinuousConvolutionSemigroup ν] :
    ν 0 = diracProba (0 : E) := by
  have h_zero : Tendsto (fun _ : ℕ ↦ ν 0) atTop (𝓝 (ν 0)) := tendsto_const_nhds
  have h_dirac : Tendsto (fun _ : ℕ ↦ ν 0) atTop (𝓝 (diracProba (0 : E))) :=
    hν.tendsto_zero.comp tendsto_const_nhds
  exact tendsto_nhds_unique h_zero h_dirac

/-- When the weak topology on probability measures is Hausdorff, a continuous convolution
semigroup has the convolution unit at time `0`. -/
instance toIsConvolutionSemigroupWithZero [hν : IsContinuousConvolutionSemigroup ν] :
    IsConvolutionSemigroupWithZero ν where
  toIsConvolutionSemigroup := hν.toIsConvolutionSemigroup
  zero_eq := by
    simp only [zero_eq_diracProba, ProbabilityMeasure.one_eq_diracProba]

end IsContinuousConvolutionSemigroup

end Continuous

variable {I : Type v} [AddSemigroup I]

/-- A one-dimensional convolution semigroup is nonnegative if each of its time marginals gives zero
mass to the negative half-line `(-∞, 0)`. -/
class IsNonnegativeConvolutionSemigroup (ν : I → ProbabilityMeasure ℝ) : Prop
    extends IsConvolutionSemigroup ν where
  /-- Each marginal is supported in `[0, ∞)`. -/
  measure_Iio_zero : ∀ t : I, (ν t : Measure ℝ) (Set.Iio 0) = 0

namespace IsNonnegativeConvolutionSemigroup

variable {ν : NNReal → ProbabilityMeasure ℝ} [IsNonnegativeConvolutionSemigroup ν]

/-- The mass of `Set.Ici a` is nondecreasing in time for a nonnegative real convolution
semigroup, since the increment law is supported on `[0, ∞)`. -/
theorem measure_Ici_mono {s t : NNReal} (hst : s ≤ t) (a : ℝ) :
    ((ν s : Measure ℝ) (Set.Ici a)) ≤ ((ν t : Measure ℝ) (Set.Ici a)) := by
  let η : Measure ℝ := ν (t - s)
  have h_nonneg_ae : ∀ᵐ y ∂η, 0 ≤ y := by
    -- Proof comment: every increment law gives zero mass to the negative half-line.
    dsimp [η]
    refine ae_iff.2 ?_
    simpa only [not_le, Set.Iio] using
      (IsNonnegativeConvolutionSemigroup.measure_Iio_zero (ν := ν) (t - s))
  have hconv : (ν t : Measure ℝ) = (ν s : Measure ℝ) ∗ η := by
    -- Proof comment: write the later time as the earlier law convolved with its increment law.
    dsimp [η]
    rw [← IsConvolutionSemigroup.convolution_eq_toMeasure (ν := ν) s (t - s),
      add_tsub_cancel_of_le hst]
  calc
    ((ν s : Measure ℝ) (Set.Ici a))
        = ∫⁻ x, (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) x ∂(ν s : Measure ℝ) := by
            symm
            exact lintegral_indicator_one measurableSet_Ici
    _ ≤
        ∫⁻ x,
          ∫⁻ y, (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) (x + y) ∂η ∂(ν s : Measure ℝ) := by
          refine lintegral_mono fun x ↦ ?_
          calc
            (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) x
                = ∫⁻ y, (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) x ∂η := by
                    dsimp [η]
                    simp
            _ ≤ ∫⁻ y, (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) (x + y) ∂η := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [h_nonneg_ae] with y hy
                  by_cases hx : a ≤ x
                  · have hxy : a ≤ x + y := le_trans hx (le_add_of_nonneg_right hy)
                    simp [Set.mem_Ici, hx, hxy]
                  · simp [Set.mem_Ici, hx]
    _ = ∫⁻ z, (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)) z ∂((ν s : Measure ℝ) ∗ η) := by
          symm
          simpa using
            (Measure.lintegral_conv
              (μ := (ν s : Measure ℝ))
              (ν := η)
              (f := (Set.Ici a).indicator (fun _ ↦ (1 : ENNReal)))
              (measurable_const.indicator measurableSet_Ici))
    _ = (((ν s : Measure ℝ) ∗ η) (Set.Ici a)) := by
          exact lintegral_indicator_one measurableSet_Ici
    _ = ((ν t : Measure ℝ) (Set.Ici a)) := by rw [hconv]

end IsNonnegativeConvolutionSemigroup
