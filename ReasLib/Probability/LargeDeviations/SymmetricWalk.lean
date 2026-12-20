/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.ContinuousSymmetric
public import ReasLib.Probability.Distributions.PoissonDifference.Transforms
public import ReasLib.Probability.LargeDeviations.Basic
public import ReasLib.Probability.LargeDeviations.RateFunction
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import ReasLib.MeasureTheory.Measure.Measurability

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Moments.Tilted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Asymptotics.SmallNoiseExpGrowth
import ReasLib.Analysis.Order.LiminfLimsup

/-!
# Large deviations for a continuous-time symmetric random walk

For a walk with jump rate `1 / 2` in each direction, the laws of
`ε X (1 / ε)` satisfy a large deviations principle at speed `1 / ε`
as `ε` decreases to zero. The good rate function is
`1 + x * arsinh x - sqrt (1 + x^2)`. The module also gives the result
for the walk realized as the difference of two independent Poisson processes.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

namespace SymmetricWalk

/-- The reciprocal of a positive scale, expressed as a nonnegative real time. -/
private def rescaledTime (ε : PositiveParameter) : NNReal :=
  Real.toNNReal ((ε : ℝ)⁻¹)

/-- The rescaled position map `ω ↦ ε X_{1 / ε}(ω)` of the continuous-time symmetric walk. -/
def rescaledPosition
    (X : NNReal → Ω → ℤ) (ε : PositiveParameter) : Ω → ℝ :=
  fun ω ↦ ε * (X (Real.toNNReal ((ε : ℝ)⁻¹)) ω : ℝ)

/-- The rescaled position map `ω ↦ ε X_{1 / ε}(ω)` is measurable when the coordinate maps of `X`
are measurable. -/
theorem measurable_rescaledPosition
    (X : NNReal → Ω → ℤ) (hXmeas : ∀ t, Measurable (X t)) (ε : PositiveParameter) :
    Measurable (rescaledPosition X ε) := by
  have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) :=
    measurable_of_countable (fun z : ℤ ↦ (z : ℝ))
  exact (measurable_const (a := (ε : ℝ))).mul (hcast.comp (hXmeas (rescaledTime ε)))

/-- The positive-parameter family of laws of `ε X_{1/ε}` under the sampling
measure of a continuous-time symmetric random walk. -/
def rescaledLaw
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) :
    PositiveProbabilityFamily ℝ :=
  fun ε ↦ hX.probabilityMeasure.map (rescaledPosition X ε)

/-- The symmetric-walk rate function
`x ↦ 1 + x arsinh(x) - sqrt (1 + x^2)`, viewed as an `ℝ≥0∞`-valued map. -/
def rate (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + x * Real.arsinh x - Real.sqrt (1 + x ^ (2 : ℕ)))

/-- Expanding `rescaledLaw` gives the pushforward law of the
rescaled position `ε X_{1/ε}`. -/
theorem rescaledLaw_apply
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) (ε : PositiveParameter) :
    rescaledLaw μ X hX ε =
      ProbabilityMeasure.mapAEMeasurable ⟨μ, hX.isProbabilityMeasure⟩
        (measurable_rescaledPosition X hX.measurable ε).aemeasurable := rfl

/-- Expanding `rate` gives the explicit formula
`x ↦ 1 + x arsinh(x) - sqrt (1 + x^2)`. -/
theorem rate_apply (x : ℝ) :
    rate x =
      ENNReal.ofReal (1 + x * Real.arsinh x - Real.sqrt (1 + x ^ (2 : ℕ))) := rfl

/-- The real-valued branch of the displayed rate formula. -/
private def rateReal (x : ℝ) : ℝ :=
  1 + x * Real.arsinh x - Real.sqrt (1 + x ^ (2 : ℕ))

/-- The real branch of the rate is continuous on `ℝ`. -/
private theorem rateReal_continuous :
    Continuous rateReal := by
  -- Proof comment: the branch is assembled from continuous arithmetic operations, `arsinh`,
  -- and the real square root.
  exact (continuous_const.add (continuous_id.mul Real.continuous_arsinh)).sub
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))

/-- The derivative of the real branch simplifies to `arsinh`. -/
private theorem hasDerivAt_rateReal (x : ℝ) :
    HasDerivAt rateReal (Real.arsinh x) x := by
  -- Proof comment: differentiate `x * arsinh x` and `sqrt (1 + x^2)` separately, then cancel the
  -- identical `x / √(1 + x^2)` terms.
  have hmulBase := (hasDerivAt_id x).mul (Real.hasDerivAt_arsinh x)
  have hone :
      HasDerivAt (fun y : ℝ ↦ 1 + y ^ (2 : ℕ)) (2 * x) x := by
    simpa [pow_two, two_mul, add_comm, add_left_comm, add_assoc] using
      ((hasDerivAt_id x).pow 2).const_add 1
  have hsq :
      HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ (2 : ℕ)))
        (x * (Real.sqrt (1 + x ^ (2 : ℕ)))⁻¹) x := by
    have hne : 1 + x ^ (2 : ℕ) ≠ 0 := by
      nlinarith [sq_nonneg x]
    have hsq' :
        HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ (2 : ℕ)))
          ((2 * x) / (2 * Real.sqrt (1 + x ^ (2 : ℕ)))) x := by
      exact hone.sqrt hne
    convert hsq' using 1 <;> ring
  have hcombined : HasDerivAt rateReal
      (0 + (1 * Real.arsinh x + x * (Real.sqrt (1 + x ^ (2 : ℕ)))⁻¹) -
        x * (Real.sqrt (1 + x ^ (2 : ℕ)))⁻¹) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hmulBase).sub hsq
  simpa only [zero_add, one_mul, add_sub_cancel_right] using hcombined

/-- The real branch is an even function. -/
private theorem rateReal_even (x : ℝ) :
    rateReal (-x) =
      rateReal x := by
  -- Proof comment: both contributions `x * arsinh x` and `√(1 + x^2)` are even.
  simp [rateReal, Real.arsinh_neg]

/-- Once `x` is past the threshold `sinh 2`, the real branch dominates
the identity function. -/
private theorem rateReal_ge_of_ge_sinh_two {x : ℝ}
    (hx : Real.sinh 2 ≤ x) :
    x ≤ rateReal x := by
  -- Proof comment: `arsinh` is increasing, so the tail hypothesis gives `arsinh x ≥ 2`, while
  -- `√(1 + x^2) ≤ x + 1` is the elementary quadratic bound on the square-root term.
  have hxnonneg : 0 ≤ x := le_trans (by positivity) hx
  have harsinh_ge : 2 ≤ Real.arsinh x := by
    simpa using (Real.arsinh_le_arsinh).2 hx
  have hmul : 2 * x ≤ x * Real.arsinh x := by
    have := mul_le_mul_of_nonneg_left harsinh_ge hxnonneg
    nlinarith
  have hsqrt_le : Real.sqrt (1 + x ^ (2 : ℕ)) ≤ x + 1 := by
    refine Real.sqrt_le_iff.mpr ?_
    constructor
    · linarith
    · nlinarith [sq_nonneg x]
  rw [rateReal]
  linarith

/-- Outside the compact core `|x| < sinh 2`, the real branch
dominates `|x|`. -/
private theorem rateReal_ge_abs_of_abs_ge_sinh_two {x : ℝ}
    (hx : Real.sinh 2 ≤ |x|) :
    |x| ≤ rateReal x := by
  -- Proof comment: on the positive side `|x| = x`; on the negative side rewrite `|x| = -x` and
  -- use the evenness of the rate to reduce to the positive-tail estimate.
  by_cases hxnonneg : 0 ≤ x
  · simpa [abs_of_nonneg hxnonneg] using
      rateReal_ge_of_ge_sinh_two
        (x := x) (by simpa [abs_of_nonneg hxnonneg] using hx)
  · have hxneg : x < 0 := lt_of_not_ge hxnonneg
    simpa [abs_of_neg hxneg, rateReal_even x] using
      rateReal_ge_of_ge_sinh_two
        (x := -x) (by simpa [abs_of_neg hxneg] using hx)

/-- The explicit rate branch is monotone on the nonnegative ray. -/
private theorem rateReal_monotoneOn_nonneg :
    MonotoneOn rateReal (Set.Ici 0) := by
  -- Proof comment: on `Ici 0`, the derivative is `arsinh`, and `arsinh x` is nonnegative exactly
  -- when `x` is nonnegative.
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    rateReal_continuous.continuousOn
    (fun x _ ↦ by
      have hdiff : DifferentiableAt ℝ rateReal x :=
        (hasDerivAt_rateReal x).differentiableAt
      exact hdiff.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_rateReal x).deriv]
  exact (Real.arsinh_nonneg_iff).2 (le_of_lt hx)

/-- Every finite sublevel of the rate function is contained in a
compact interval cut out by the tail estimate. -/
private theorem isCompact_rate_sublevel :
    (a : NNReal) → IsCompact (rate ⁻¹' Set.Iic (a : ENNReal)) := by
  intro a
  let B : ℝ := max (a : ℝ) (Real.sinh 2)
  have hcont : Continuous rate := ENNReal.continuous_ofReal.comp rateReal_continuous
  have hsubset :
      rate ⁻¹' Set.Iic (a : ENNReal) ⊆ Set.Icc (-B) B := by
    intro x hx
    have hxrate : rate x ≤ (a : ENNReal) := by
      simpa [Set.mem_preimage] using hx
    have hreal : rateReal x ≤ (a : ℝ) := by
      simpa [rate, rateReal]
        using (ENNReal.ofReal_le_coe.mp hxrate)
    have habs_le : |x| ≤ B := by
      by_cases htail : Real.sinh 2 ≤ |x|
      · exact (le_trans
          (rateReal_ge_abs_of_abs_ge_sinh_two htail) hreal).trans
            (le_max_left _ _)
      · exact (lt_of_not_ge htail).le.trans (le_max_right _ _)
    exact abs_le.mp habs_le
  -- Proof comment: the rate is continuous, so the sublevel set is closed; the tail estimate keeps
  -- it inside one compact interval.
  exact (isCompact_Icc : IsCompact (Set.Icc (-B) B)).of_isClosed_subset
    (IsClosed.preimage hcont isClosed_Iic) hsubset

-- Proof sketch: the real-valued branch is continuous and coercive, so the `ℝ≥0∞`-valued rate
-- function is lower semicontinuous and its finite sublevel sets are compact in `ℝ`.
/-- The explicit rate function of the rescaled continuous-time symmetric walk is a good rate
function on `ℝ`. -/
instance instIsGoodRateFunctionRate :
    IsGoodRateFunction rate := by
  refine ⟨?_, ?_⟩
  · -- Proof comment: the displayed rate function is the `ENNReal.ofReal` image of a continuous
    -- real branch, hence lower semicontinuous.
    exact (ENNReal.continuous_ofReal.comp rateReal_continuous).lowerSemicontinuous
  · -- Proof comment: the compact-sublevel helper packages both the continuity and the tail bound.
    intro a
    exact isCompact_rate_sublevel a

-- Proof sketch: compute the second derivative of the real-valued branch
-- `x ↦ 1 + x arsinh(x) - sqrt (1 + x^2)` as `(1 + x^2)^(-1/2)`, which is nonnegative on `ℝ`,
-- and conclude convexity on the whole line.
/-- The finite real-valued branch of the rate function is convex on `ℝ`. -/
theorem convex_realRate :
    ConvexOn ℝ univ
      (fun x : ℝ ↦ 1 + x * Real.arsinh x - Real.sqrt (1 + x ^ (2 : ℕ))) := by
  -- Proof comment: the derivative of the branch is `arsinh`, and `arsinh` is monotone on `ℝ`,
  -- so the branch is convex by the standard derivative criterion.
  have hdiff : Differentiable ℝ rateReal := by
    intro x
    exact (hasDerivAt_rateReal x).differentiableAt
  have hmono : Monotone (deriv rateReal) := by
    intro x y hxy
    rw [(hasDerivAt_rateReal x).deriv,
      (hasDerivAt_rateReal y).deriv]
    exact (Real.arsinh_le_arsinh).2 hxy
  exact hmono.convexOn_univ_of_deriv hdiff

/-- The explicit rate branch is the affine tilt cost at the optimizer
`t = arsinh x`. -/
private theorem rateReal_eq_affineAtArsinh (x : ℝ) :
    rateReal x =
      Real.arsinh x * x - (Real.cosh (Real.arsinh x) - 1) := by
  -- Proof comment: substitute the hyperbolic identity
  -- `cosh (arsinh x) = sqrt (1 + x^2)` into the displayed branch formula.
  rw [rateReal]
  ring_nf
  rw [Real.cosh_arsinh]

/-- The rescaled time parameter `rescaledTime ε` is exactly the
positive reciprocal `ε⁻¹` on the real line. -/
private theorem coe_rescaledTime (ε : PositiveParameter) :
    ((rescaledTime ε : NNReal) : ℝ) = (ε : ℝ)⁻¹ := by
  -- Proof comment: `rescaledTime` is defined by `Real.toNNReal` applied to a nonnegative
  -- reciprocal.
  have hε_nonneg : 0 ≤ (ε : ℝ)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt ε.2)
  simp [rescaledTime, Real.toNNReal_of_nonneg hε_nonneg]

/-- The rescaled one-time law is the pushforward of the canonical
increment law at time `1 / ε` by the scaling map `z ↦ ε z`. -/
theorem toMeasure_rescaledLaw_eq_map
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) (ε : PositiveParameter) :
    (rescaledLaw μ X hX ε : Measure ℝ) =
      ((symmetricPoissonDifferenceLaw (Real.toNNReal ((ε : ℝ)⁻¹)) : Measure ℤ).map
        (fun z : ℤ ↦ ε * (z : ℝ))) := by
  have hscaleMeas : Measurable (fun z : ℤ ↦ ε * (z : ℝ)) := by
    have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) :=
      measurable_of_countable (fun z : ℤ ↦ (z : ℝ))
    exact (measurable_const (a := (ε : ℝ))).mul hcast
  have hscaleLaw :
      HasLaw
        (fun z : ℤ ↦ ε * (z : ℝ))
        (((symmetricPoissonDifferenceLaw (rescaledTime ε) : Measure ℤ).map
          (fun z : ℤ ↦ ε * (z : ℝ))) : Measure ℝ)
        (symmetricPoissonDifferenceLaw (rescaledTime ε) : Measure ℤ) := by
    exact ⟨hscaleMeas.aemeasurable, rfl⟩
  have hrescaledLaw :
      HasLaw
        (rescaledPosition X ε)
        (((symmetricPoissonDifferenceLaw (rescaledTime ε) : Measure ℤ).map
          (fun z : ℤ ↦ ε * (z : ℝ))) : Measure ℝ)
        μ := by
    -- Proof comment: compose the canonical one-time marginal law with the deterministic scaling
    -- map on `ℤ`.
    exact hscaleLaw.comp (hX.hasLaw_position (rescaledTime ε))
  -- Proof comment: compare the two pushforward descriptions of the same rescaled random variable.
  change Measure.map (rescaledPosition X ε) μ = _
  exact hrescaledLaw.map_eq

/-- The moment-generating function of the rescaled law can be computed
from the canonical increment law at time `1 / ε` through the scaling map `z ↦ ε z`. -/
private theorem mgf_rescaledLaw_eq_incrementLaw
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    (ε : PositiveParameter) (s : ℝ) :
    mgf id (rescaledLaw μ X hX ε) s =
      mgf (fun z : ℤ ↦ ε * (z : ℝ))
        (symmetricPoissonDifferenceLaw (rescaledTime ε)) s := by
  have hscaleMeas :
      AEMeasurable (fun z : ℤ ↦ ε * (z : ℝ))
        (symmetricPoissonDifferenceLaw (rescaledTime ε) : Measure ℤ) := by
    have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) :=
      measurable_of_countable (fun z : ℤ ↦ (z : ℝ))
    exact ((measurable_const (a := (ε : ℝ))).mul hcast).aemeasurable
  -- Proof comment: once the rescaled law is rewritten as a pushforward, `mgf_id_map` turns the
  -- moment-generating function into the one for the scaled increment random variable.
  rw [toMeasure_rescaledLaw_eq_map μ X hX ε]
  exact congrFun (mgf_id_map hscaleMeas) s

/-- The rescaled family has the exact exponential moment obtained by
evaluating the increment-law mgf at the tilted slope `ε u`. -/
theorem mgf_rescaledLaw
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    (ε : PositiveParameter) (u : ℝ) :
    mgf id (rescaledLaw μ X hX ε) u =
      Real.exp ((ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * u) - 1)) := by
  -- Proof comment: rewrite the rescaled law through the canonical increment law and use the
  -- scaling rule `mgf (ε X)(u) = mgf X (ε u)`.
  calc
    mgf id (rescaledLaw μ X hX ε) u
        = mgf (fun z : ℤ ↦ ε * (z : ℝ))
            (symmetricPoissonDifferenceLaw (rescaledTime ε)) u := by
              exact mgf_rescaledLaw_eq_incrementLaw μ X hX ε u
    _ = mgf (fun z : ℤ ↦ (z : ℝ))
          (symmetricPoissonDifferenceLaw (rescaledTime ε)) ((ε : ℝ) * u) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              (ProbabilityTheory.mgf_const_mul
                (μ := (symmetricPoissonDifferenceLaw (rescaledTime ε) :
                  Measure ℤ))
                (X := fun z : ℤ ↦ (z : ℝ)) (α := (ε : ℝ)) (t := u))
    _ = Real.exp (((rescaledTime ε : NNReal) : ℝ) * (Real.cosh ((ε : ℝ) * u) - 1)) := by
          rw [mgf_symmetricPoissonDifferenceLaw]
    _ = Real.exp ((ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * u) - 1)) := by
          rw [coe_rescaledTime]

/-- The rescaled family has cumulant-generating function
`u ↦ ε⁻¹ (cosh (ε u) - 1)`. -/
theorem cgf_rescaledLaw
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    (ε : PositiveParameter) (u : ℝ) :
    cgf id (rescaledLaw μ X hX ε) u =
      (ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * u) - 1) := by
  -- Proof comment: the exact rescaled mgf is an exponential, so the logarithm again removes the
  -- outer `exp`.
  rw [cgf, mgf_rescaledLaw, Real.log_exp]

/-- The exact rescaled cgf differentiates to `u ↦ sinh (ε u)`. -/
private theorem deriv_rescaledCgf
    (ε : PositiveParameter) :
    deriv (fun s : ℝ ↦ (ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * s) - 1)) =
      fun s : ℝ ↦ Real.sinh ((ε : ℝ) * s) := by
  -- Proof comment: differentiate `cosh (ε s)` pointwise by the chain rule and cancel the
  -- prefactor `ε⁻¹`.
  funext s
  have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
  have hmul :
      HasDerivAt (fun u : ℝ ↦ (ε : ℝ) * u) (ε : ℝ) s := by
    simpa [one_mul] using (hasDerivAt_id' s).const_mul (ε : ℝ)
  have hbase :
      HasDerivAt
        (fun u : ℝ ↦ Real.cosh ((ε : ℝ) * u) - 1)
        (Real.sinh ((ε : ℝ) * s) * (ε : ℝ)) s := by
    simpa using ((Real.hasDerivAt_cosh ((ε : ℝ) * s)).comp s hmul).sub_const 1
  convert (hbase.const_mul ((ε : ℝ)⁻¹)).deriv using 1
  simp [div_eq_mul_inv, hεne, mul_assoc, mul_comm, mul_left_comm]

/-- The exact rescaled cgf has second derivative
`u ↦ ε cosh (ε u)`. -/
private theorem iteratedDerivTwo_rescaledCgf
    (ε : PositiveParameter) :
    iteratedDeriv 2 (fun s : ℝ ↦ (ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * s) - 1)) =
      fun s : ℝ ↦ (ε : ℝ) * Real.cosh ((ε : ℝ) * s) := by
  -- Proof comment: differentiate the first-derivative formula `sinh (ε s)` once more.
  funext s
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    deriv_rescaledCgf]
  have hmul :
      HasDerivAt (fun u : ℝ ↦ (ε : ℝ) * u) (ε : ℝ) s := by
    simpa [one_mul] using (hasDerivAt_id' s).const_mul (ε : ℝ)
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    ((Real.hasDerivAt_sinh ((ε : ℝ) * s)).comp s hmul).deriv

/-- The rescaled one-time law has finite exponential moments at every
real tilt. -/
private theorem integrableExpSet_rescaledLaw
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    (ε : PositiveParameter) :
    integrableExpSet id (rescaledLaw μ X hX ε) = Set.univ := by
  ext u
  constructor
  · intro _
    simp
  · intro _
    by_contra hu
    have hZero :
        mgf id (rescaledLaw μ X hX ε) u = 0 :=
      mgf_undef (μ := (rescaledLaw μ X hX ε : Measure ℝ))
        (X := id) (t := u) hu
    have hMgf :
        mgf id (rescaledLaw μ X hX ε) u =
          Real.exp ((ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * u) - 1)) :=
      mgf_rescaledLaw μ X hX ε u
    rw [hZero] at hMgf
    exact (Real.exp_pos _).ne' hMgf.symm

/-- Tilting the rescaled law at slope `t / ε` centers it at
`sinh t` and gives variance `ε cosh t`. -/
private theorem tiltedMeanVariance
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    (t : ℝ) (ε : PositiveParameter) :
    let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
    (ν.tilted (fun x ↦ (t / (ε : ℝ)) * x))[id] = Real.sinh t ∧
      Var[id; ν.tilted (fun x ↦ (t / (ε : ℝ)) * x)] = (ε : ℝ) * Real.cosh t := by
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  have htInt : t / (ε : ℝ) ∈ interior (integrableExpSet id ν) := by
    -- Proof comment: the exact mgf is finite for every tilt, so the interior domain is all of
    -- `ℝ`.
    rw [integrableExpSet_rescaledLaw
      (μ := μ) (X := X) (hX := hX) ε]
    simp [ν]
  have hcgf :
      cgf id ν = fun s : ℝ ↦ (ε : ℝ)⁻¹ * (Real.cosh ((ε : ℝ) * s) - 1) := by
    -- Proof comment: normalize the cgf once so the tilted moment formulas can read off the
    -- derivatives syntactically.
    funext s
    simpa [ν] using cgf_rescaledLaw
      (μ := μ) (X := X) hX ε s
  have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
  refine ⟨?_, ?_⟩
  · -- Proof comment: the tilted mean is the first derivative of the exact cgf at `t / ε`.
    have hMoment :
        (ν.tilted (fun x ↦ (t / (ε : ℝ)) * x))[id] = deriv (cgf id ν) (t / (ε : ℝ)) := by
      simpa [id] using
        (integral_tilted_mul_self (μ := ν) (X := id) (t := t / (ε : ℝ)) htInt)
    rw [hMoment, hcgf, deriv_rescaledCgf]
    simp [div_eq_mul_inv, hεne, mul_assoc, mul_comm, mul_left_comm]
  · -- Proof comment: the tilted variance is the second derivative of the same exact cgf.
    have hVariance :
        Var[id; ν.tilted (fun x ↦ (t / (ε : ℝ)) * x)] =
          iteratedDeriv 2 (cgf id ν) (t / (ε : ℝ)) := by
      simpa [id] using
        (variance_tilted_mul (μ := ν) (X := id) (t := t / (ε : ℝ)) htInt)
    rw [hVariance, hcgf, iteratedDerivTwo_rescaledCgf]
    simp [div_eq_mul_inv, hεne, mul_assoc, mul_comm, mul_left_comm]

/-- Taking the union of two events costs only the vanishing penalty
`ε log 2` on top of the larger scaled exponent. -/
private theorem scaledLogMass_union_le
    {E : Type*} [MeasurableSpace E] {ι : Type*}
    (μ : ι → Measure E) (ε : ι → PositiveParameter) (s t : Set E) (i : ι) :
    scaledLogMassAlong μ ε (s ∪ t) i ≤
      ((((ε i : ℝ) * Real.log 2 : ℝ) : EReal)) +
        max (scaledLogMassAlong μ ε s i) (scaledLogMassAlong μ ε t i) := by
  let α : EReal := ((ε i : ℝ) : EReal)
  let a : ℝ≥0∞ := μ i s
  let b : ℝ≥0∞ := μ i t
  have hα : (0 : EReal) ≤ α := by
    have hα_real : 0 ≤ (ε i : ℝ) := le_of_lt (show 0 < (ε i : ℝ) from (ε i).2)
    simpa [α] using (show (0 : EReal) ≤ ((ε i : ℝ) : EReal) from by
      exact_mod_cast hα_real)
  have hUnionMass : μ i (s ∪ t) ≤ a + b := by
    simpa [a, b] using measure_union_le s t (μ := μ i)
  have hAddLe : a + b ≤ (2 : ℝ≥0∞) * max a b := by
    calc
      a + b ≤ max a b + max a b := by
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = (2 : ℝ≥0∞) * max a b := by
        simp [two_mul]
  have hLog :
      ENNReal.log (μ i (s ∪ t)) ≤ ENNReal.log ((2 : ℝ≥0∞) * max a b) := by
    exact ENNReal.log_monotone (hUnionMass.trans hAddLe)
  have hMul :
      α * ENNReal.log (μ i (s ∪ t)) ≤ α * ENNReal.log ((2 : ℝ≥0∞) * max a b) := by
    exact mul_le_mul_of_nonneg_left hLog hα
  have hα_ne_top : α ≠ ⊤ := by
    simp [α]
  have hlogTwo :
      ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
    simpa using (ENNReal.log_ofReal_of_pos (show 0 < (2 : ℝ) by norm_num))
  rw [scaledLogMassAlong_def, scaledLogMassAlong_def, scaledLogMassAlong_def]
  refine le_trans hMul ?_
  rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top hα hα_ne_top, hlogTwo]
  rcases le_total a b with hab | hba
  · -- Proof comment: when the right event has larger mass, it controls the union exponent.
    have hmono : α * ENNReal.log a ≤ α * ENNReal.log b := by
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hab) hα
    rw [max_eq_right hab, max_eq_right hmono]
    simpa [α, mul_comm, mul_left_comm, mul_assoc]
  · -- Proof comment: the symmetric branch uses the left event as the dominant exponent.
    have hmono : α * ENNReal.log b ≤ α * ENNReal.log a := by
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hba) hα
    rw [max_eq_left hba, max_eq_left hmono]
    simpa [α, mul_comm, mul_left_comm, mul_assoc]

/-- Every scaled logarithmic mass is nonpositive for a family of
probability measures because event masses are at most `1`. -/
private theorem scaledLogMass_nonpos
    {E : Type*} [MeasurableSpace E] {ι : Type*}
    (μ : ι → ProbabilityMeasure E)
    (ε : ι → PositiveParameter) (s : Set E) (i : ι) :
    scaledLogMassAlong (fun j ↦ (μ j : Measure E)) ε s i ≤ 0 := by
  -- Proof comment: `μ i s ≤ 1`, hence `log (μ i s) ≤ 0`; multiplying by the positive speed keeps
  -- the inequality.
  rw [scaledLogMassAlong_def]
  have hlog_nonpos : ENNReal.log ((μ i : Measure E) s) ≤ 0 :=
    ENNReal.log_le_zero_iff.mpr prob_le_one
  have hε_nonneg : (0 : EReal) ≤ ((ε i : ℝ) : EReal) := by
    exact_mod_cast le_of_lt (ε i).2
  calc
    ((ε i : ℝ) : EReal) * ENNReal.log ((μ i : Measure E) s) ≤ ((ε i : ℝ) : EReal) * 0 := by
      exact mul_le_mul_of_nonneg_left hlog_nonpos hε_nonneg
    _ = 0 := by simp

/-- If a probability measure puts less than `1 / 2` mass on the
complement of a measurable set, then the set itself carries at least `1 / 2` mass. -/
private theorem one_half_le_measure_of_compl_lt_half
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    (hcompl : μ sᶜ < (1 / 2 : ℝ≥0∞)) :
    (1 / 2 : ℝ≥0∞) ≤ μ s := by
  have hsum : μ s + μ sᶜ = 1 := by
    simpa using prob_add_prob_compl (μ := μ) hs
  have hsum_real :
      (μ s).toReal + (μ sᶜ).toReal = 1 := by
    simpa [ENNReal.toReal_add, measure_ne_top μ _] using congrArg ENNReal.toReal hsum
  have hcompl_real : (μ sᶜ).toReal < (1 / 2 : ℝ) := by
    have hcompl' : μ sᶜ < ENNReal.ofReal (1 / 2 : ℝ) := by
      simpa using hcompl
    simpa using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hcompl'
  have hset_real : (1 / 2 : ℝ) ≤ (μ s).toReal := by
    linarith
  have hset : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ s := by
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).2 hset_real
  simpa using hset

/-- The lower comparison term `ε log (1 / 2)` is eventually above any
strictly negative test value along the positive-parameter filter. -/
private theorem eventually_lt_scaledLogHalf {y : EReal} (hy : y < 0) :
    ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
      y < ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) := by
  have hbase :
      Filter.Tendsto (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        (𝓝[>] (0 : ℝ)) (nhds (0 : EReal)) :=
    ENNReal.tendsto_smallNoiseLogConst (b := (1 / 2 : ℝ≥0∞)) (by norm_num) (by simp)
  have hcoe :
      Filter.Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) :=
    le_of_eq positiveParameterFilter_map_coe
  have htendsto :
      Filter.Tendsto
        (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        positiveParameterFilter (nhds (0 : EReal)) := by
    -- Proof comment: reindex the standard small-noise limit along the positive-parameter filter.
    exact hbase.comp hcoe
  -- Proof comment: `Ioi y` is a neighborhood of `0`, so eventual membership yields the strict
  -- lower comparison needed for the change-of-measure estimate.
  exact htendsto (Ioi_mem_nhds hy)

/-- Under the tilt at slope `t / ε`, the rescaled law eventually puts
at least half of its mass on the centered window around `sinh t`. -/
private theorem tiltedWindow_eventually_ge_half
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {t δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in positiveParameterFilter,
      (1 / 2 : ℝ≥0∞) ≤
        ((rescaledLaw μ X hX ε : Measure ℝ).tilted
          (fun x ↦ (t / (ε : ℝ)) * x))
          (Set.Ioo (Real.sinh t - δ) (Real.sinh t + δ)) := by
  have hcoe :
      Filter.Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
    -- Proof comment: the positive-parameter filter is exactly the right-neighborhood filter at
    -- `0` after coercion.
    simpa [Filter.Tendsto] using (le_of_eq positiveParameterFilter_map_coe)
  have hEventuallySmall :
      ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
        ((ε : ℝ) * Real.cosh t) / δ ^ (2 : ℕ) < (1 / 2 : ℝ) := by
    have hbound : 0 < δ ^ (2 : ℕ) / (2 * Real.cosh t) := by
      positivity
    have hEventuallyEps :
        ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
          (ε : ℝ) < δ ^ (2 : ℕ) / (2 * Real.cosh t) := by
      exact hcoe (nhdsWithin_le_nhds (Iio_mem_nhds hbound))
    filter_upwards [hEventuallyEps] with ε hε
    have hδsq_pos : 0 < δ ^ (2 : ℕ) := by positivity
    apply (div_lt_iff₀ hδsq_pos).2
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hmul :
        (ε : ℝ) * Real.cosh t <
          (δ ^ (2 : ℕ) / (2 * Real.cosh t)) * Real.cosh t := by
      exact mul_lt_mul_of_pos_right hε hcosh_pos
    have hcancel :
        (δ ^ (2 : ℕ) / (2 * Real.cosh t)) * Real.cosh t = δ ^ (2 : ℕ) / 2 := by
      field_simp [(show Real.cosh t ≠ 0 by positivity)]
    calc
      (ε : ℝ) * Real.cosh t < (δ ^ (2 : ℕ) / (2 * Real.cosh t)) * Real.cosh t := hmul
      _ = δ ^ (2 : ℕ) / 2 := hcancel
      _ = (1 / 2 : ℝ) * δ ^ (2 : ℕ) := by ring
  filter_upwards [hEventuallySmall] with ε hεsmall
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  let νt : Measure ℝ := ν.tilted (fun x ↦ (t / (ε : ℝ)) * x)
  have hInt :
      Integrable (fun x : ℝ ↦ Real.exp ((t / (ε : ℝ)) * x)) ν := by
    -- Proof comment: the exact rescaled law has finite exponential moments at every tilt.
    have hmem : t / (ε : ℝ) ∈ integrableExpSet id ν := by
      rw [integrableExpSet_rescaledLaw
        (μ := μ) (X := X) (hX := hX) ε]
      simp [ν]
    exact integrable_of_mem_integrableExpSet hmem
  let tiltedLaw : ProbabilityMeasure ℝ := ⟨νt, isProbabilityMeasure_tilted hInt⟩
  have htInt : t / (ε : ℝ) ∈ interior (integrableExpSet id ν) := by
    -- Proof comment: the same all-tilts integrability also puts the chosen tilt in the interior
    -- domain required by the `tilted` moment API.
    rw [integrableExpSet_rescaledLaw
      (μ := μ) (X := X) (hX := hX) ε]
    simp [ν]
  have hMeanVar :=
      tiltedMeanVariance
        (μ := μ) (X := X) hX t ε
  have hMean : νt[id] = Real.sinh t := by
    simpa [ν, νt] using hMeanVar.1
  have hVar : Var[id; νt] = (ε : ℝ) * Real.cosh t := by
    simpa [ν, νt] using hMeanVar.2
  have hMemLp : MemLp id 2 νt := by
    -- Proof comment: finite exponential moments put the tilted identity random variable in
    -- `L²`, so Chebyshev applies.
    simpa [νt] using
      (memLp_tilted_mul (μ := ν) (X := id) (t := t / (ε : ℝ)) htInt 2)
  let center : ℝ := νt[id]
  have hChebyshev :
      νt {x | δ ≤ |x - center|} ≤
        ENNReal.ofReal (((ε : ℝ) * Real.cosh t) / δ ^ (2 : ℕ)) := by
    -- Proof comment: Chebyshev controls the complement of the centered window by the tilted
    -- variance divided by `δ²`.
    have hCheb := meas_ge_le_variance_div_sq
      (μ := (tiltedLaw : Measure ℝ)) (X := id) hMemLp (c := δ) hδ
    change νt {x | δ ≤ |x - center|} ≤ ENNReal.ofReal (Var[id; νt] / δ ^ 2) at hCheb
    simpa only [hVar] using hCheb
  have hcomplSubset :
      (Set.Ioo (Real.sinh t - δ) (Real.sinh t + δ))ᶜ ⊆ {x | δ ≤ |x - center|} := by
    -- Proof comment: outside the interval `(sinh t - δ, sinh t + δ)`, the centered distance from
    -- `sinh t` is at least `δ`.
    intro x hx
    have hxnot : x ∉ Set.Ioo (Real.sinh t - δ) (Real.sinh t + δ) := by simpa using hx
    change δ ≤ |x - νt[id]|
    rw [hMean]
    by_cases hleft : x ≤ Real.sinh t - δ
    · have hnonpos : x - Real.sinh t ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
    · have hright : Real.sinh t + δ ≤ x := by
        by_contra hright
        exact hxnot ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
      have hnonneg : 0 ≤ x - Real.sinh t := by linarith
      rw [abs_of_nonneg hnonneg]
      linarith
  have hBoundLt :
      ENNReal.ofReal (((ε : ℝ) * Real.cosh t) / δ ^ (2 : ℕ)) < (1 / 2 : ℝ≥0∞) := by
    simpa using
      (ENNReal.ofReal_lt_ofReal_iff (show 0 < (1 / 2 : ℝ) by positivity)).2 hεsmall
  have hcomplLt :
      νt (Set.Ioo (Real.sinh t - δ) (Real.sinh t + δ))ᶜ < (1 / 2 : ℝ≥0∞) := by
    exact lt_of_le_of_lt (le_trans (measure_mono hcomplSubset) hChebyshev) hBoundLt
  exact one_half_le_measure_of_compl_lt_half
    (μ := (tiltedLaw : Measure ℝ))
    (s := Set.Ioo (Real.sinh t - δ) (Real.sinh t + δ))
    measurableSet_Ioo hcomplLt

/-- The exact cgf gives the left-tail Chernoff bound in scaled
logarithmic form. -/
private theorem closedLeftHalfline_le_tilt
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {a t : ℝ} (ht : t ≤ 0) (ε : PositiveParameter) :
    scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Iic a) ε ≤
      -(((t * a - (Real.cosh t - 1) : ℝ) : EReal)) := by
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  have hInt : Integrable (fun x : ℝ ↦ Real.exp ((t / (ε : ℝ)) * x)) ν := by
    -- Proof comment: the exact rescaled mgf is strictly positive, so the integrand cannot fall
    -- into the undefined branch.
    by_contra hNotInt
    have hZero : mgf id ν (t / (ε : ℝ)) = 0 := by
      exact mgf_undef (μ := ν) (X := id) (t := t / (ε : ℝ)) hNotInt
    have hMgf :
        mgf id ν (t / (ε : ℝ)) =
          Real.exp ((ε : ℝ)⁻¹ * (Real.cosh t - 1)) := by
      have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
      rw [mgf_rescaledLaw]
      congr 1
      field_simp [hεne]
    rw [hZero] at hMgf
    exact (Real.exp_pos _).ne' hMgf.symm
  have hChernoff :
      ν.real (Set.Iic a) ≤ Real.exp (-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ))) := by
    exact measure_le_le_exp_cgf (μ := ν) (X := id) (ε := a) (t := t / (ε : ℝ))
      (div_nonpos_of_nonpos_of_nonneg ht (le_of_lt ε.2)) hInt
  have hMassLe :
      ν (Set.Iic a) ≤ ENNReal.ofReal (Real.exp (-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ)))) := by
    rw [← MeasureTheory.ofReal_measureReal (μ := ν) (s := Set.Iic a)]
    exact ENNReal.ofReal_le_ofReal hChernoff
  have hLogMass :
      ENNReal.log (ν (Set.Iic a)) ≤
        (((-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
    calc
      ENNReal.log (ν (Set.Iic a)) ≤
          ENNReal.log (ENNReal.ofReal (Real.exp (-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ))))) :=
        ENNReal.log_monotone hMassLe
      _ = (((-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hε_nonneg : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hEvalCgf :
      cgf id ν (t / (ε : ℝ)) = (ε : ℝ)⁻¹ * (Real.cosh t - 1) := by
    have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
    rw [cgf_rescaledLaw]
    congr 1
    field_simp [hεne]
  have hAlg :
      (ε : ℝ) * (-(t / (ε : ℝ)) * a + (ε : ℝ)⁻¹ * (Real.cosh t - 1)) =
        -(t * a - (Real.cosh t - 1)) := by
    have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
    field_simp [hεne]
    ring
  calc
    scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Iic a) ε
      = ((ε : ℝ) : EReal) * ENNReal.log (ν (Set.Iic a)) := by
          simp [ν, scaledLogMassAlong_def]
    _ ≤ ((ε : ℝ) : EReal) *
          (((-(t / (ε : ℝ)) * a + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
            exact mul_le_mul_of_nonneg_left hLogMass hε_nonneg
    _ = -(((t * a - (Real.cosh t - 1) : ℝ) : EReal)) := by
          rw [hEvalCgf]
          exact_mod_cast hAlg

/-- The exact cgf gives the right-tail Chernoff bound in scaled
logarithmic form. -/
private theorem closedRightHalfline_le_tilt
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {b t : ℝ} (ht : 0 ≤ t) (ε : PositiveParameter) :
    scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Ici b) ε ≤
      -(((t * b - (Real.cosh t - 1) : ℝ) : EReal)) := by
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  have hInt : Integrable (fun x : ℝ ↦ Real.exp ((t / (ε : ℝ)) * x)) ν := by
    -- Proof comment: as in the left-tail case, the exact mgf formula excludes the undefined
    -- branch.
    by_contra hNotInt
    have hZero : mgf id ν (t / (ε : ℝ)) = 0 := by
      exact mgf_undef (μ := ν) (X := id) (t := t / (ε : ℝ)) hNotInt
    have hMgf :
        mgf id ν (t / (ε : ℝ)) =
          Real.exp ((ε : ℝ)⁻¹ * (Real.cosh t - 1)) := by
      have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
      rw [mgf_rescaledLaw]
      congr 1
      field_simp [hεne]
    rw [hZero] at hMgf
    exact (Real.exp_pos _).ne' hMgf.symm
  have hChernoff :
      ν.real (Set.Ici b) ≤ Real.exp (-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ))) := by
    exact measure_ge_le_exp_cgf (μ := ν) (X := id) (ε := b) (t := t / (ε : ℝ))
      (div_nonneg ht (le_of_lt ε.2)) hInt
  have hMassLe :
      ν (Set.Ici b) ≤ ENNReal.ofReal (Real.exp (-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ)))) := by
    rw [← MeasureTheory.ofReal_measureReal (μ := ν) (s := Set.Ici b)]
    exact ENNReal.ofReal_le_ofReal hChernoff
  have hLogMass :
      ENNReal.log (ν (Set.Ici b)) ≤
        (((-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
    calc
      ENNReal.log (ν (Set.Ici b)) ≤
          ENNReal.log (ENNReal.ofReal (Real.exp (-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ))))) :=
        ENNReal.log_monotone hMassLe
      _ = (((-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hε_nonneg : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hEvalCgf :
      cgf id ν (t / (ε : ℝ)) = (ε : ℝ)⁻¹ * (Real.cosh t - 1) := by
    have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
    rw [cgf_rescaledLaw]
    congr 1
    field_simp [hεne]
  have hAlg :
      (ε : ℝ) * (-(t / (ε : ℝ)) * b + (ε : ℝ)⁻¹ * (Real.cosh t - 1)) =
        -(t * b - (Real.cosh t - 1)) := by
    have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
    field_simp [hεne]
    ring
  calc
    scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Ici b) ε
      = ((ε : ℝ) : EReal) * ENNReal.log (ν (Set.Ici b)) := by
          simp [ν, scaledLogMassAlong_def]
    _ ≤ ((ε : ℝ) : EReal) *
          (((-(t / (ε : ℝ)) * b + cgf id ν (t / (ε : ℝ)) : ℝ) : EReal)) := by
            exact mul_le_mul_of_nonneg_left hLogMass hε_nonneg
    _ = -(((t * b - (Real.cosh t - 1) : ℝ) : EReal)) := by
          rw [hEvalCgf]
          exact_mod_cast hAlg

/-- The real branch of the rate vanishes at the origin. -/
private theorem rateReal_zero :
    rateReal 0 = 0 := by
  simp [rateReal]

/-- The real branch of the rate is nonnegative everywhere. -/
private theorem rateReal_nonneg (x : ℝ) :
    0 ≤ rateReal x := by
  by_cases hx : 0 ≤ x
  · have hmono :=
      rateReal_monotoneOn_nonneg
        (show (0 : ℝ) ∈ Set.Ici 0 by simp)
        (show x ∈ Set.Ici 0 by simpa using hx) hx
    simpa [rateReal_zero] using hmono
  · have hxlt : x < 0 := lt_of_not_ge hx
    have hnonneg : 0 ≤ -x := by linarith
    have hmono :=
      rateReal_monotoneOn_nonneg
        (show (0 : ℝ) ∈ Set.Ici 0 by simp)
        (show -x ∈ Set.Ici 0 by simpa using hnonneg) hnonneg
    have hnonnegNeg : 0 ≤ rateReal (-x) := by
      simpa [rateReal_zero] using hmono
    simpa [rateReal_even x] using hnonnegNeg

/-- Coercing the `ENNReal`-valued rate to `EReal` recovers the real
branch. -/
private theorem coe_rate_ereal (x : ℝ) :
    (((rate x : ENNReal) : EReal)) =
      ((rateReal x : ℝ) : EReal) := by
  -- Proof comment: the `ENNReal`-valued rate is defined by `ENNReal.ofReal`, and the real branch
  -- is already known to be nonnegative, so coercing to `EReal` simply returns that branch.
  change (((ENNReal.ofReal (rateReal x) : ENNReal) : EReal)) =
      ((rateReal x : ℝ) : EReal)
  rw [ENNReal.ofReal_eq_coe_nnreal (rateReal_nonneg x)]
  rfl

/-- The explicit rate depends only on `|x|`. -/
private theorem rateReal_abs (x : ℝ) :
    rateReal |x| =
      rateReal x := by
  by_cases hx : 0 ≤ x
  · simp [abs_of_nonneg hx]
  · have hxlt : x < 0 := lt_of_not_ge hx
    simpa [abs_of_neg hxlt, rateReal_even x]

/-- A closed set in `ℝ` that misses `0` stays a positive distance
away from the origin. -/
private theorem exists_pos_le_abs_of_isClosed_of_zero_not_mem {F : Set ℝ} (hF : IsClosed F)
    (h0 : (0 : ℝ) ∉ F) :
    ∃ r > 0, ∀ x ∈ F, r ≤ |x| := by
  have hnhds : Fᶜ ∈ 𝓝 (0 : ℝ) := hF.isOpen_compl.mem_nhds (by simpa using h0)
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨r, hrpos, hrsub⟩
  refine ⟨r, hrpos, ?_⟩
  intro x hx
  -- Proof comment: points of `F` cannot lie in the open ball around `0` contained in `Fᶜ`.
  by_contra hxlt
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hxlt
  exact (hrsub hxball) hx

/-- The centered interval around `x` has the correct lower
pointwise exponent bound for the optimizer `t = arsinh x`. -/
private theorem centeredInterval_exponent_le_affineError
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {x δ z : ℝ} (hδ : 0 < δ) {ε : PositiveParameter}
    (hz : z ∈ Set.Ioo (x - δ) (x + δ)) :
    ((Real.arsinh x) / (ε : ℝ)) * z -
        cgf id (rescaledLaw μ X hX ε)
          ((Real.arsinh x) / (ε : ℝ)) ≤
      (rateReal x + |Real.arsinh x| * δ) / (ε : ℝ) := by
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
  have hzAbs : |z - x| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hmulAbs :
      |Real.arsinh x * (z - x)| ≤ |Real.arsinh x| * δ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hzAbs.le (abs_nonneg _)
  have hmulLe :
      Real.arsinh x * (z - x) ≤ |Real.arsinh x| * δ := by
    exact le_trans (le_abs_self _) hmulAbs
  have hNumerator :
      Real.arsinh x * z - (Real.cosh (Real.arsinh x) - 1) ≤
        rateReal x + |Real.arsinh x| * δ := by
    rw [rateReal_eq_affineAtArsinh]
    have hsplit :
        Real.arsinh x * z =
          Real.arsinh x * x + Real.arsinh x * (z - x) := by
      ring
    rw [hsplit]
    linarith
  have hArg :
      (ε : ℝ) * (Real.arsinh x / (ε : ℝ)) = Real.arsinh x := by
    field_simp [hεne]
  have hRewrite :
      ((Real.arsinh x) / (ε : ℝ)) * z -
          cgf id (rescaledLaw μ X hX ε)
            ((Real.arsinh x) / (ε : ℝ)) =
        (Real.arsinh x * z - (Real.cosh (Real.arsinh x) - 1)) / (ε : ℝ) := by
    rw [cgf_rescaledLaw, hArg]
    field_simp [hεne]
  -- Proof comment: after evaluating the cgf at the optimizer, the exponent becomes the affine
  -- cost `I(x) + arsinh(x) * (z - x)` divided by `ε`, and `|z - x| < δ` controls the error term.
  rw [hRewrite]
  exact div_le_div_of_nonneg_right hNumerator (le_of_lt ε.2)

/-- A half-mass lower bound under the tilted law yields the fixed-`ε`
centered-interval scaled-log lower bound. -/
private theorem centeredInterval_scaledLog_ge_halfCorrection
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {x δ : ℝ} (hδ : 0 < δ) (ε : PositiveParameter)
    (hHalf :
      (1 / 2 : ℝ≥0∞) ≤
        ((rescaledLaw μ X hX ε : Measure ℝ).tilted
          (fun z ↦ ((Real.arsinh x) / (ε : ℝ)) * z))
          (Set.Ioo (x - δ) (x + δ))) :
    (((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞)) -
        ((rateReal x + |Real.arsinh x| * δ : ℝ) : EReal) ≤
      scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Ioo (x - δ) (x + δ)) ε := by
  let ν : Measure ℝ := (rescaledLaw μ X hX ε : Measure ℝ)
  let A : Set ℝ := Set.Ioo (x - δ) (x + δ)
  let c : ℝ := rateReal x + |Real.arsinh x| * δ
  have hεne : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
  have hInt :
      Integrable (fun z : ℝ ↦ Real.exp (((Real.arsinh x) / (ε : ℝ)) * z)) ν := by
    have hmem :
        (Real.arsinh x) / (ε : ℝ) ∈ integrableExpSet id ν := by
      rw [integrableExpSet_rescaledLaw
        (μ := μ) (X := X) (hX := hX) ε]
      simp [ν]
    exact integrable_of_mem_integrableExpSet hmem
  have hTiltApply :
      (ν.tilted (fun z ↦ ((Real.arsinh x) / (ε : ℝ)) * z)) A =
        ∫⁻ z in A,
          ENNReal.ofReal
            (Real.exp
              (((Real.arsinh x) / (ε : ℝ)) * z -
                cgf id ν ((Real.arsinh x) / (ε : ℝ)))) ∂ν := by
    -- Proof comment: this is the tilted-event formula rewritten directly in terms of
    -- the exact cgf of the rescaled law.
    simpa [A, ν] using
      (ProbabilityTheory.tilted_mul_apply_cgf'
        (μ := ν) (X := id) (t := (Real.arsinh x) / (ε : ℝ))
        (s := A) measurableSet_Ioo hInt)
  have hMassLe :
      (ν.tilted (fun z ↦ ((Real.arsinh x) / (ε : ℝ)) * z)) A ≤
        ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ν A := by
    calc
      (ν.tilted (fun z ↦ ((Real.arsinh x) / (ε : ℝ)) * z)) A =
          ∫⁻ z in A,
            ENNReal.ofReal
              (Real.exp
                (((Real.arsinh x) / (ε : ℝ)) * z -
                  cgf id ν ((Real.arsinh x) / (ε : ℝ)))) ∂ν := hTiltApply
      _ ≤ ∫⁻ _z in A, ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
            exact ENNReal.ofReal_le_ofReal <|
              Real.exp_le_exp.mpr <|
                centeredInterval_exponent_le_affineError
                  (μ := μ) (X := X) hX hδ (ε := ε) hz
      _ = ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ν A := by
            simp [A, MeasureTheory.lintegral_const]
  have hLog :
      ENNReal.log (1 / 2 : ℝ≥0∞) ≤
        (((c / (ε : ℝ) : ℝ) : EReal)) + ENNReal.log (ν A) := by
    calc
      ENNReal.log (1 / 2 : ℝ≥0∞) ≤
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ν A) := by
            exact ENNReal.log_monotone (le_trans hHalf hMassLe)
      _ = (((c / (ε : ℝ) : ℝ) : EReal)) + ENNReal.log (ν A) := by
            rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hεNonneg : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hUpper :
      ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
        ((c : ℝ) : EReal) +
          scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id A ε := by
    have hMul :
        ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
          ((ε : ℝ) : EReal) *
            ((((c / (ε : ℝ) : ℝ) : EReal)) + ENNReal.log (ν A)) := by
      exact mul_le_mul_of_nonneg_left hLog hεNonneg
    calc
      ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
          ((ε : ℝ) : EReal) *
            ((((c / (ε : ℝ) : ℝ) : EReal)) + ENNReal.log (ν A)) := hMul
      _ = ((ε : ℝ) : EReal) * (((c / (ε : ℝ) : ℝ) : EReal)) +
            ((ε : ℝ) : EReal) * ENNReal.log (ν A) := by
              rw [EReal.left_distrib_of_nonneg_of_ne_top hεNonneg (by simp)]
      _ = ((c : ℝ) : EReal) +
            scaledLogMassAlong
              (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
              id A ε := by
              have hAlg : (ε : ℝ) * (c / (ε : ℝ)) = c := by
                field_simp [hεne]
              have hAlgEReal :
                  ((ε : ℝ) : EReal) * (((c / (ε : ℝ) : ℝ) : EReal)) =
                    ((c : ℝ) : EReal) := by
                exact_mod_cast hAlg
              rw [hAlgEReal, scaledLogMassAlong_def]
              simp [A, ν]
  -- Proof comment: taking `log` turns the tilted half-mass lower bound into an affine lower bound
  -- for the original interval mass, and the finite correction term is moved to the left-hand side.
  have hUpper' :
      ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
        ((rateReal x + |Real.arsinh x| * δ : ℝ) : EReal) +
          scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id (Set.Ioo (x - δ) (x + δ)) ε := by
    simpa [A, c, add_assoc, add_comm, add_left_comm] using hUpper
  exact EReal.sub_le_of_le_add' hUpper'

/-- The centered interval around `x` has the correct lower
change-of-measure exponent up to the affine error `|arsinh x| δ`. -/
private theorem centeredInterval_liminf_ge_affineError
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {x δ : ℝ} (hδ : 0 < δ) :
    -((rateReal x + |Real.arsinh x| * δ : ℝ) : EReal) ≤
      Filter.liminf
        (scaledLogMassAlong
          (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
          id (Set.Ioo (x - δ) (x + δ)))
        positiveParameterFilter := by
  let c : ℝ := rateReal x + |Real.arsinh x| * δ
  have hHalfEventually :
      ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
        (1 / 2 : ℝ≥0∞) ≤
          ((rescaledLaw μ X hX ε : Measure ℝ).tilted
            (fun z ↦ ((Real.arsinh x) / (ε : ℝ)) * z))
            (Set.Ioo (x - δ) (x + δ)) := by
    -- Proof comment: specialize the existing tilted half-mass theorem at the optimizer
    -- `t = arsinh x`, so the tilted window is exactly the centered interval around `x`.
    simpa [sub_eq_add_neg, Real.sinh_arsinh] using
      (tiltedWindow_eventually_ge_half
        (μ := μ) (X := X) hX (t := Real.arsinh x) (δ := δ) hδ)
  rw [Filter.le_liminf_iff']
  intro y hy
  have hyShift : y + ((c : ℝ) : EReal) < 0 := by
    -- Proof comment: rewrite the target comparison `y < -c` as a negative shifted value so the
    -- standard `ε log (1/2)` error term can absorb it.
    exact EReal.add_lt_of_lt_sub <| by simpa [c, sub_eq_add_neg] using hy
  filter_upwards [eventually_lt_scaledLogHalf hyShift, hHalfEventually] with ε hyε hHalf
  have hyCompare :
      y <
        (((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞)) -
          ((c : ℝ) : EReal) := by
    exact
      (EReal.lt_sub_iff_add_lt (.inl (by simp)) (.inl (by simp))).2 <|
        by simpa [add_comm, add_left_comm, add_assoc] using hyε
  exact hyCompare.le.trans <|
    centeredInterval_scaledLog_ge_halfCorrection
      (μ := μ) (X := X) hX hδ ε hHalf

/-- The deterministic union penalty `ε log 2` vanishes along the
positive-parameter filter. -/
private theorem scaledLogTwoCorrection_tendsto_zero :
    Filter.Tendsto
      (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞))
      positiveParameterFilter (nhds (0 : EReal)) := by
  have hbase := ENNReal.tendsto_smallNoiseLogConst (b := (2 : ℝ≥0∞))
    (by norm_num) (by simp)
  have hcoe :
      Filter.Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) :=
    le_of_eq positiveParameterFilter_map_coe
  exact hbase.comp hcoe

/-- Any strict comparison value above the closed-set rate infimum can
be converted into a symmetric tail cutoff. -/
private theorem exists_tailCutoff_of_lt_rateInf
    {C : Set ℝ} {y : ℝ}
    (hC : IsClosed C) (hCne : C.Nonempty) (h0 : (0 : ℝ) ∉ C)
    (hy :
      ((y : EReal)) >
        -sInf
          ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C)) :
    ∃ r > 0,
      C ⊆ Set.Iic (-r) ∪ Set.Ici r ∧
        -(((rateReal r : ℝ) : EReal)) < (y : EReal) := by
  by_cases hyPos : 0 < y
  · rcases exists_pos_le_abs_of_isClosed_of_zero_not_mem hC h0 with ⟨r, hr, hrabs⟩
    refine ⟨r, hr, ?_, ?_⟩
    · intro x hx
      have hxabs : r ≤ |x| := hrabs x hx
      -- Proof comment: once `|x|` is at least the cutoff radius, `x` must lie in one of the two
      -- closed tails.
      by_cases hxle : x ≤ -r
      · exact Or.inl hxle
      · have hxr : r ≤ x := by
          by_contra hxr
          have hxIoo : x ∈ Set.Ioo (-r) r := by
            exact ⟨lt_of_not_ge hxle, lt_of_not_ge hxr⟩
          have hlt : |x| < r := by
            exact abs_lt.2 hxIoo
          exact (not_lt_of_ge hxabs) hlt
        exact Or.inr hxr
    · -- Proof comment: a positive comparison value dominates every negative tail exponent.
      have hltReal : -rateReal r < y := by
        have hnonneg : 0 ≤ rateReal r :=
          rateReal_nonneg r
        linarith
      exact_mod_cast hltReal
  · have hyNonpos : y ≤ 0 := le_of_not_gt hyPos
    have hyInf :
        (((-y : ℝ)) : EReal) <
          sInf
            ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C) := by
      simpa using EReal.neg_strictAnti hy
    rcases hCne with ⟨x₀, hx₀⟩
    rcases exists_between hyInf with ⟨z, hyz, hzInf⟩
    have hzTop : z ≠ ⊤ := by
      exact ne_top_of_lt (lt_of_lt_of_le hzInf (sInf_le ⟨x₀, hx₀, rfl⟩))
    have hzBot : z ≠ ⊥ := ne_bot_of_gt hyz
    let a : ℝ := z.toReal
    have haEq : ((a : ℝ) : EReal) = z := by
      simpa [a] using EReal.coe_toReal hzTop hzBot
    have haPos : 0 < a := by
      have hnonneg : 0 ≤ -y := by linarith
      have hlt : (0 : EReal) < (a : ℝ) := by
        rw [haEq]
        exact lt_of_le_of_lt (by exact_mod_cast hnonneg) hyz
      exact_mod_cast hlt
    let B : ℝ := max (Real.sinh 2) a
    have hBnonneg : 0 ≤ B := by
      dsimp [B]
      exact le_trans (by positivity) (le_max_left _ _)
    have hRateB_ge_a : a ≤ rateReal B := by
      have hBsinh : Real.sinh 2 ≤ B := by
        dsimp [B]
        exact le_max_left _ _
      have hBtail : B ≤ rateReal B :=
        rateReal_ge_of_ge_sinh_two hBsinh
      have haB : a ≤ B := by
        dsimp [B]
        exact le_max_right _ _
      exact le_trans haB hBtail
    have haMem :
        a ∈ Set.Icc
          (rateReal 0)
          (rateReal B) := by
      rw [rateReal_zero]
      exact ⟨haPos.le, hRateB_ge_a⟩
    rcases
        (rateReal_continuous.continuousOn.surjOn_Icc
          (s := Set.Icc (0 : ℝ) B)
          (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) B by simpa [hBnonneg])
          (show B ∈ Set.Icc (0 : ℝ) B by simpa [hBnonneg]))
          haMem with
      ⟨r, hrMem, hrEq⟩
    have hrNonneg : 0 ≤ r := hrMem.1
    have hrPos : 0 < r := by
      by_contra hr0
      have hrZero : r = 0 := le_antisymm (le_of_not_gt hr0) hrNonneg
      have : a = 0 := by simpa [hrZero, rateReal_zero] using hrEq.symm
      exact haPos.ne' this
    refine ⟨r, hrPos, ?_, ?_⟩
    · intro x hx
      have haxE :
          ((a : ℝ) : EReal) <
            ((rateReal |x| : ℝ) : EReal) := by
        rw [haEq]
        have hrate :
            z < ((rate x : ENNReal) : EReal) := by
          exact lt_of_lt_of_le hzInf (sInf_le ⟨x, hx, rfl⟩)
        simpa [coe_rate_ereal,
          rateReal_abs] using hrate
      have hax :
          a < rateReal |x| := by
        exact_mod_cast haxE
      have hrabs : r ≤ |x| := by
        by_contra hlt
        have hlt' : |x| < r := lt_of_not_ge hlt
        have hrateLe :
            rateReal |x| ≤
              rateReal r := by
          exact
            rateReal_monotoneOn_nonneg
              (show |x| ∈ Set.Ici 0 by exact abs_nonneg x)
              (show r ∈ Set.Ici 0 by exact hrNonneg)
              hlt'.le
        have : a < a := by
          simpa [hrEq] using lt_of_lt_of_le hax hrateLe
        exact lt_irrefl _ this
      -- Proof comment: `r ≤ |x|` excludes the open core `(-r, r)`, so `x` belongs to one tail.
      by_cases hxle : x ≤ -r
      · exact Or.inl hxle
      · have hxr : r ≤ x := by
          by_contra hxr
          have hxIoo : x ∈ Set.Ioo (-r) r := by
            exact ⟨lt_of_not_ge hxle, lt_of_not_ge hxr⟩
          have hlt : |x| < r := by
            exact abs_lt.2 hxIoo
          exact (not_lt_of_ge hrabs) hlt
        exact Or.inr hxr
    · -- Proof comment: the chosen level `a` lies strictly above `-y`, and `a = I(r)` by
      -- construction, so the tail exponent at `r` is strictly below `y`.
      have hay : -y < a := by
        rw [← haEq] at hyz
        exact_mod_cast hyz
      have hltReal : -rateReal r < y := by
        have hrate : -y < rateReal r := by simpa [hrEq] using hay
        linarith
      exact_mod_cast hltReal

/-- The symmetric two-tail event has the expected Chernoff upper
bound. -/
private theorem symmetricTail_limsup_le_neg_rate
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X)
    {r : ℝ} (hr : 0 < r) :
    Filter.limsup
      (scaledLogMassAlong
        (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
        id (Set.Iic (-r) ∪ Set.Ici r))
      positiveParameterFilter ≤
      -(((rateReal r : ℝ) : EReal)) := by
  let L : Set ℝ := Set.Iic (-r)
  let R : Set ℝ := Set.Ici r
  have hLeftPointwise :
      ∀ ε : PositiveParameter,
        scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id L ε ≤
          -(((rateReal r : ℝ) : EReal)) := by
    intro ε
    -- Proof comment: optimize the left-tail Chernoff bound at the negative slope
    -- `t = -arsinh r`.
    have ht : -Real.arsinh r ≤ 0 := by
      have harsinh_nonneg : 0 ≤ Real.arsinh r := (Real.arsinh_nonneg_iff).2 hr.le
      linarith
    calc
      scaledLogMassAlong
          (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
          id L ε
        ≤ -((((-Real.arsinh r) * (-r) - (Real.cosh (-Real.arsinh r) - 1) : ℝ) : EReal)) := by
            simpa [L] using
              closedLeftHalfline_le_tilt
                (μ := μ) (X := X) hX (a := -r) (t := -Real.arsinh r) ht ε
      _ = -(((rateReal r : ℝ) : EReal)) := by
            congr 1
            rw [rateReal_eq_affineAtArsinh,
              Real.cosh_neg, neg_mul_neg]
  have hRightPointwise :
      ∀ ε : PositiveParameter,
        scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id R ε ≤
          -(((rateReal r : ℝ) : EReal)) := by
    intro ε
    -- Proof comment: the right-tail Chernoff bound uses the positive optimizer `t = arsinh r`.
    have ht : 0 ≤ Real.arsinh r := (Real.arsinh_nonneg_iff).2 hr.le
    calc
      scaledLogMassAlong
          (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
          id R ε
        ≤ -((((Real.arsinh r) * r - (Real.cosh (Real.arsinh r) - 1) : ℝ) : EReal)) := by
            simpa [R] using
              closedRightHalfline_le_tilt
                (μ := μ) (X := X) hX (b := r) (t := Real.arsinh r) ht ε
      _ = -(((rateReal r : ℝ) : EReal)) := by
            congr 1
            rw [rateReal_eq_affineAtArsinh]
  have hUnionPointwise :
      ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
        scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id (L ∪ R) ε ≤
          ((ε : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞) +
            max
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id L ε)
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id R ε) := by
    exact Filter.Eventually.of_forall fun ε ↦ by
      have hlogTwo : ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        simpa using (ENNReal.log_ofReal_of_pos (show 0 < (2 : ℝ) by norm_num))
      simpa [L, R, hlogTwo, EReal.coe_mul] using
        scaledLogMass_union_le
          (μ := fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
          id L R ε
  have hLeftLimsup :
      Filter.limsup
          (scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id L)
          positiveParameterFilter ≤
        -(((rateReal r : ℝ) : EReal)) :=
    Filter.limsup_le_of_le
      (hf := by
        simpa [Filter.IsCoboundedUnder] using
          (Filter.isCobounded_le_of_bot :
            (Filter.map
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id L)
              positiveParameterFilter).IsCobounded (· ≤ ·)))
      (Filter.Eventually.of_forall hLeftPointwise)
  have hRightLimsup :
      Filter.limsup
          (scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id R)
          positiveParameterFilter ≤
        -(((rateReal r : ℝ) : EReal)) :=
    Filter.limsup_le_of_le
      (hf := by
        simpa [Filter.IsCoboundedUnder] using
          (Filter.isCobounded_le_of_bot :
            (Filter.map
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id R)
              positiveParameterFilter).IsCobounded (· ≤ ·)))
      (Filter.Eventually.of_forall hRightPointwise)
  calc
    Filter.limsup
        (scaledLogMassAlong
          (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
          id (Set.Iic (-r) ∪ Set.Ici r))
        positiveParameterFilter
      = Filter.limsup
          (scaledLogMassAlong
            (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id (L ∪ R))
          positiveParameterFilter := by simp [L, R]
    _ ≤ Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞) +
              max
                (scaledLogMassAlong
                  (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                  id L ε)
                (scaledLogMassAlong
                  (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                  id R ε))
          positiveParameterFilter := by
            exact Filter.limsup_le_limsup hUnionPointwise
    _ =
        Filter.limsup
          (fun ε : PositiveParameter ↦
            max
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id L ε)
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id R ε))
          positiveParameterFilter := by
            simpa [add_comm] using
              ENNReal.limsup_add_tendsto_zero_right
                (f := fun ε : PositiveParameter ↦
                  max
                    (scaledLogMassAlong
                      (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                      id L ε)
                    (scaledLogMassAlong
                      (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                      id R ε))
                (g := fun ε : PositiveParameter ↦
                  ((ε : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞))
                scaledLogTwoCorrection_tendsto_zero
    _ = max
          (Filter.limsup
            (scaledLogMassAlong
              (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
              id L)
            positiveParameterFilter)
          (Filter.limsup
            (scaledLogMassAlong
              (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
              id R)
            positiveParameterFilter) := by
              simpa using
                (limsup_max
                  (f := positiveParameterFilter)
                  (u := scaledLogMassAlong
                    (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                    id L)
                  (v := scaledLogMassAlong
                    (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                    id R))
    _ ≤ -(((rateReal r : ℝ) : EReal)) := by
          exact max_le hLeftLimsup hRightLimsup

/-- For a continuous-time symmetric random walk on `ℤ` with jump rates `1 / 2`
to the right and left, the family of laws `P_{ε X_{1/ε}}` satisfies the large deviations
principle as `ε ↓ 0`, with rate function
`I(x) = 1 + x arsinh(x) - sqrt (1 + x^2)`. -/
theorem rescaled_hasLDP
    (μ : Measure Ω)
    (X : NNReal → Ω → ℤ)
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) :
    HasLargeDeviationsPrinciple
      (rescaledLaw μ X hX)
      rate := by
  refine
    { lowerSemicontinuous :=
        instIsGoodRateFunctionRate.lowerSemicontinuous
      open_lower_bound := ?_
      closed_upper_bound := ?_ }
  · intro U hU
    by_cases hEmpty : U = ∅
    · simp [hEmpty]
    have hUne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    rw [Filter.le_liminf_iff']
    intro y hy
    by_cases hyBot : y = ⊥
    · rcases hUne with ⟨x, hxU⟩
      rcases Metric.isOpen_iff.mp hU x hxU with ⟨δ, hδ, hSubset⟩
      rw [Real.ball_eq_Ioo] at hSubset
      have hIntervalLiminf :
          (⊥ : EReal) <
            Filter.liminf
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - δ) (x + δ)))
              positiveParameterFilter := by
        have hLower :
            -((rateReal x + |Real.arsinh x| * δ : ℝ) : EReal) ≤
              Filter.liminf
                (scaledLogMassAlong
                  (fun ε ↦
                    (rescaledLaw μ X hX ε : Measure ℝ))
                  id (Set.Ioo (x - δ) (x + δ)))
                positiveParameterFilter :=
          centeredInterval_liminf_ge_affineError
            (μ := μ) (X := X) hX hδ
        have hFinite :
            (⊥ : EReal) <
              -((rateReal x + |Real.arsinh x| * δ : ℝ) :
                EReal) := by
          have hRate :
              (⊥ : EReal) <
                -((rateReal x : ℝ) : EReal) := by
            simpa using (EReal.bot_lt_coe (-rateReal x))
          have hErr :
              (⊥ : EReal) <
                -((|Real.arsinh x| * δ : ℝ) : EReal) := by
            simpa using (EReal.bot_lt_coe (-(|Real.arsinh x| * δ : ℝ)))
          have hSum :
              (((rateReal x + |Real.arsinh x| * δ : ℝ) :
                EReal)) =
                ((rateReal x : ℝ) : EReal) +
                  ((|Real.arsinh x| * δ : ℝ) : EReal) := by
            simp
          have hNeg :
              -((rateReal x + |Real.arsinh x| * δ : ℝ) :
                EReal) =
                -((rateReal x : ℝ) : EReal) +
                  -((|Real.arsinh x| * δ : ℝ) : EReal) := by
            rw [hSum]
            simpa only [sub_eq_add_neg] using
              EReal.neg_add
                (x := ((rateReal x : ℝ) : EReal))
                (y := ((|Real.arsinh x| * δ : ℝ) : EReal))
                (.inl (by simp)) (.inl (by simp))
          rw [hNeg]
          exact (EReal.bot_lt_add_iff).2 ⟨hRate, hErr⟩
        exact lt_of_lt_of_le hFinite hLower
      have hEventuallyInterval :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            (⊥ : EReal) <
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - δ) (x + δ)) ε := by
        exact Filter.eventually_lt_of_lt_liminf hIntervalLiminf
      have hEventuallyMono :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - δ) (x + δ)) ε ≤
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id U ε := by
        exact Filter.Eventually.of_forall fun ε ↦
          scaledLogMassAlong_mono
            (μ := fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id hSubset ε
      filter_upwards [hEventuallyInterval, hEventuallyMono] with ε hεInterval hεMono
      simpa [hyBot] using hεInterval.le.trans hεMono
    have hyTop : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hy le_top)
    let yr : ℝ := y.toReal
    have hyr : ((yr : ℝ) : EReal) = y := by
      simpa [yr] using EReal.coe_toReal hyTop hyBot
    have hyInf :
        sInf
            ((fun x ↦ ((rate x : ENNReal) : EReal)) '' U) <
          -y := by
      simpa using EReal.neg_strictAnti hy
    obtain ⟨z, hzInf, hzy⟩ := exists_between hyInf
    obtain ⟨w, hwImage, hwz⟩ :=
      exists_lt_of_csInf_lt
        (s := ((fun x ↦ ((rate x : ENNReal) : EReal)) '' U))
        (show
          Set.Nonempty
            (((fun x ↦ ((rate x : ENNReal) : EReal)) '' U))
            from
          hUne.image (fun x ↦ ((rate x : ENNReal) :
            EReal)))
        hzInf
    rcases hwImage with ⟨x, hxU, rfl⟩
    have hyRate :
        y < -(((rateReal x : ℝ) : EReal)) := by
      have hyzNeg : y < -z := by
        simpa using EReal.neg_strictAnti hzy
      have hzwNeg :
          -z < -(((rateReal x : ℝ) : EReal)) := by
        simpa [coe_rate_ereal] using
          EReal.neg_strictAnti hwz
      exact hyzNeg.trans hzwNeg
    have hyRateReal : yr < -rateReal x := by
      have hyRateE :
          ((yr : ℝ) : EReal) <
            -(((rateReal x : ℝ) : EReal)) := by
        rw [hyr]
        exact hyRate
      exact_mod_cast hyRateE
    rcases Metric.isOpen_iff.mp hU x hxU with ⟨r, hrPos, hSubset⟩
    rw [Real.ball_eq_Ioo] at hSubset
    let a : ℝ := |Real.arsinh x|
    let gap : ℝ := -rateReal x - yr
    have hGapPos : 0 < gap := by
      dsimp [gap]
      linarith
    by_cases haZero : a = 0
    · let d : ℝ := r / 2
      have hdPos : 0 < d := by
        dsimp [d]
        positivity
      have hdLtR : d < r := by
        dsimp [d]
        linarith
      have hIntervalSubset : Set.Ioo (x - d) (x + d) ⊆ U := by
        apply Set.Subset.trans ?_ hSubset
        intro z hz
        constructor <;> linarith [hz.1, hz.2, hdLtR]
      have hyAtD :
          y <
            -((rateReal x + |Real.arsinh x| * d : ℝ) : EReal) := by
        rw [show |Real.arsinh x| = a by rfl, haZero, zero_mul, add_zero]
        exact hyRate
      have hIntervalLiminf :
          y <
            Filter.liminf
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)))
              positiveParameterFilter := by
        exact lt_of_lt_of_le hyAtD
          (centeredInterval_liminf_ge_affineError
            (μ := μ) (X := X) hX hdPos)
      have hEventuallyInterval :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            y <
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)) ε := by
        exact Filter.eventually_lt_of_lt_liminf hIntervalLiminf
      have hEventuallyMono :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)) ε ≤
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id U ε := by
        exact Filter.Eventually.of_forall fun ε ↦
          scaledLogMassAlong_mono
            (μ := fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id hIntervalSubset ε
      filter_upwards [hEventuallyInterval, hEventuallyMono] with ε hεInterval hεMono
      exact hεInterval.le.trans hεMono
    · let d : ℝ := min (r / 2) (gap / (2 * a))
      have haPos : 0 < a := by
        have haNonneg : 0 ≤ a := by
          dsimp [a]
          exact abs_nonneg _
        exact lt_of_le_of_ne haNonneg (Ne.symm haZero)
      have hdPos : 0 < d := by
        dsimp [d]
        have hrHalfPos : 0 < r / 2 := by positivity
        have hgapHalfPos : 0 < gap / (2 * a) := by
          have hTwoaPos : 0 < 2 * a := by positivity
          exact div_pos hGapPos hTwoaPos
        exact lt_min hrHalfPos hgapHalfPos
      have hdLeR : d ≤ r / 2 := by
        dsimp [d]
        exact min_le_left _ _
      have hErrorLt : a * d < gap := by
        have hdLe : d ≤ gap / (2 * a) := by
          dsimp [d]
          exact min_le_right _ _
        have hmulLe : a * d ≤ a * (gap / (2 * a)) := by
          exact mul_le_mul_of_nonneg_left hdLe (abs_nonneg _)
        have hhalf :
            a * (gap / (2 * a)) = gap / 2 := by
          field_simp [haZero]
        have hgapHalf : gap / 2 < gap := by linarith
        exact lt_of_le_of_lt (by simpa [hhalf] using hmulLe) hgapHalf
      have hyAtDReal :
          yr < -(rateReal x + a * d) := by
        dsimp [gap] at hErrorLt
        linarith
      have hyAtD :
          y <
            -((rateReal x + |Real.arsinh x| * d : ℝ) : EReal) := by
        rw [show |Real.arsinh x| = a by rfl, ← hyr]
        exact_mod_cast hyAtDReal
      have hIntervalSubset : Set.Ioo (x - d) (x + d) ⊆ U := by
        apply Set.Subset.trans ?_ hSubset
        intro z hz
        constructor <;> linarith [hz.1, hz.2, hdLeR]
      have hIntervalLiminf :
          y <
            Filter.liminf
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)))
              positiveParameterFilter := by
        exact lt_of_lt_of_le hyAtD
          (centeredInterval_liminf_ge_affineError
            (μ := μ) (X := X) hX hdPos)
      have hEventuallyInterval :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            y <
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)) ε := by
        exact Filter.eventually_lt_of_lt_liminf hIntervalLiminf
      have hEventuallyMono :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Ioo (x - d) (x + d)) ε ≤
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id U ε := by
        exact Filter.Eventually.of_forall fun ε ↦
          scaledLogMassAlong_mono
            (μ := fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id hIntervalSubset ε
      filter_upwards [hEventuallyInterval, hEventuallyMono] with ε hεInterval hεMono
      exact hεInterval.le.trans hεMono
  · intro C hC
    by_cases hEmpty : C = ∅
    · have hEventually :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (∅ : Set ℝ) ε = ⊥ := by
        filter_upwards [Filter.Eventually.of_forall fun ε : PositiveParameter ↦ ε.2] with ε hε
        have hεE : (0 : EReal) < ((ε : ℝ) : EReal) := by
          exact_mod_cast hε
        rw [scaledLogMassAlong_def]
        simp [EReal.mul_bot_of_pos hεE]
      have hEmptyLimsup :
          Filter.limsup
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (∅ : Set ℝ))
              positiveParameterFilter ≤
            -sInf ((fun x ↦ ((rate x : ENNReal) : EReal)) ''
              (∅ : Set ℝ)) := by
        rw [Filter.limsup_congr hEventually]
        simp
      simpa [hEmpty] using hEmptyLimsup
    by_cases h0 : (0 : ℝ) ∈ C
    · have hEventually :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id C ε ≤ 0 := by
        exact Filter.Eventually.of_forall fun ε ↦
          scaledLogMass_nonpos
            (μ := rescaledLaw μ X hX) (ε := id) C ε
      have hLimsupNonpos :
          Filter.limsup
              (scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id C)
              positiveParameterFilter ≤
            0 :=
        Filter.limsup_le_of_le
          (hf := by
            simpa [Filter.IsCoboundedUnder] using
              (Filter.isCobounded_le_of_bot :
                (Filter.map
                  (scaledLogMassAlong
                    (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                    id C)
                  positiveParameterFilter).IsCobounded (· ≤ ·)))
          hEventually
      have hZeroMem :
          (0 : EReal) ∈
            ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C) := by
        refine ⟨0, h0, ?_⟩
        simpa [rateReal_zero] using
          (coe_rate_ereal 0)
      have hRateNonneg :
          ∀ z ∈
              ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C),
            (0 : EReal) ≤ z := by
        rintro z ⟨x, hx, rfl⟩
        simpa [coe_rate_ereal] using
          (show (0 : EReal) ≤ ((rateReal x : ℝ) : EReal) by
            exact_mod_cast rateReal_nonneg x)
      have hsInfEq :
          sInf
              ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C) =
            (0 : EReal) := by
        refine le_antisymm (sInf_le hZeroMem) (le_sInf hRateNonneg)
      simpa [hsInfEq] using hLimsupNonpos
    · have hCne : C.Nonempty := by
        by_contra hCne
        exact hEmpty (Set.not_nonempty_iff_eq_empty.mp hCne)
      rw [Filter.limsup_le_iff']
      intro y hy
      by_cases hyTop : y = ⊤
      · simp [hyTop]
      obtain ⟨z, hzLeft, hzRight⟩ := exists_between hy
      have hzBot : z ≠ ⊥ := ne_bot_of_gt hzLeft
      have hzTop : z ≠ ⊤ := ne_top_of_lt (hzRight.trans_le le_top)
      let yz : ℝ := z.toReal
      have hyz :
          ((yz : ℝ) : EReal) >
            -sInf
              ((fun x ↦ ((rate x : ENNReal) : EReal)) '' C) := by
        -- Proof comment: choose a finite real comparison level strictly between the target upper
        -- bound and the ambient test value `y`.
        rw [EReal.coe_toReal hzTop hzBot]
        exact hzLeft
      rcases
          exists_tailCutoff_of_lt_rateInf
            hC hCne h0 hyz with
        ⟨r, hr, hSubset, hTailRateLt⟩
      have hMonoEventually :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id C ε ≤
              scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Iic (-r) ∪ Set.Ici r) ε := by
        exact Filter.Eventually.of_forall fun ε ↦
          scaledLogMassAlong_mono
            (μ := fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
            id hSubset ε
      have hTailEventually :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            scaledLogMassAlong
                (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                id (Set.Iic (-r) ∪ Set.Ici r) ε < z := by
        have hTailLimsupLt :
            Filter.limsup
                (scaledLogMassAlong
                  (fun ε ↦ (rescaledLaw μ X hX ε : Measure ℝ))
                  id (Set.Iic (-r) ∪ Set.Ici r))
                positiveParameterFilter < z := by
          rw [← EReal.coe_toReal hzTop hzBot]
          exact
            (symmetricTail_limsup_le_neg_rate
              (μ := μ) (X := X) hX hr).trans_lt hTailRateLt
        exact Filter.eventually_lt_of_limsup_lt hTailLimsupLt
      filter_upwards [hMonoEventually, hTailEventually] with ε hεMono hεTail
      exact hεMono.trans (hεTail.le.trans hzRight.le)

/-- The rescaled difference of two independent Poisson paths of rate `1 / 2`
satisfies the large deviations principle with the symmetric-walk rate. -/
theorem rescaled_hasLDP_of_eq_poissonDifference
    (μ : Measure Ω)
    (X : NNReal → Ω → ℤ)
    {Nright Nleft : NNReal → Ω → ℕ}
    (hNright : IsPoissonProcess (1 / 2 : NNReal) μ Nright)
    (hNleft : IsPoissonProcess (1 / 2 : NNReal) μ Nleft)
    (hindep : IndepFun (fun ω t ↦ Nright t ω) (fun ω t ↦ Nleft t ω) μ)
    (hX : X = fun t ω ↦ (Nright t ω : ℤ) - Nleft t ω) :
    HasLargeDeviationsPrinciple
      (rescaledLaw μ X
        (IsContinuousTimeSymmetricRandomWalk.of_eq_poissonDifference
          μ X hNright hNleft hindep hX))
      rate := by
  exact rescaled_hasLDP
    μ X
    (IsContinuousTimeSymmetricRandomWalk.of_eq_poissonDifference
      μ X hNright hNleft hindep hX)

end SymmetricWalk

end ProbabilityTheory
