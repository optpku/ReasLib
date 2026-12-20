/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PredictableSimple.L2
public import ReasLib.Probability.Process.ElementaryIntegral
import Mathlib.Topology.DenseEmbedding

/-!
# Brownian Itô integrals on the predictable L² closure

`BrownianItoIntegral` is a continuous linear extension of the elementary
terminal Brownian integral to the time-space `L²` closure of square-integrable
predictable simple processes. Density gives uniqueness, and convergence of
simple integrands in the closure gives `L²` convergence of their integrals.

The finite-time integral applies the terminal map to an integrand cut off at
that time. Interval integrals are differences of these values, with the terminal
integral used for an infinite right endpoint.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- A terminal Brownian Itô integral is a continuous linear map from the `L²` closure of globally
square-integrable predictable simple processes to `L²(μ)` that extends the terminal Brownian
elementary integral. -/
class BrownianItoIntegral
    (μ : Measure Ω) (ℱ : Filtration NNReal mΩ) (W : NNReal → Ω → ℝ)
    extends PredictableSimpleProcessL2Closure ℱ μ →L[ℝ] Lp ℝ 2 μ where
  /-- On every globally square-integrable predictable simple process, the terminal map agrees
  almost everywhere with the terminal Brownian elementary integral. -/
  ae_eq_brownianElementaryIntegralAtInfinity
      (H : MeasureTheory.PredictableSimpleProcess ℱ)
      (hH : MemLp (MeasureTheory.processToTimeSpaceFun (H : NNReal → Ω → ℝ)) (2 : ℝ≥0∞)
        (MeasureTheory.processMeasure μ)) :
      ((toContinuousLinearMap
        (PredictableSimpleProcessL2Closure.ofSimpleL2
          (predictableSimpleProcessToL2 H hH))) :
        Ω → ℝ) =ᵐ[μ]
      MeasureTheory.brownianElementaryIntegralAtInfinity W H

/-- A terminal Brownian Itô integral is unique because its values on the dense simple submodule
are prescribed by the terminal Brownian elementary integral. -/
instance BrownianItoIntegral.instSubsingleton
    (μ : Measure Ω) (ℱ : Filtration NNReal mΩ) (W : NNReal → Ω → ℝ) :
    Subsingleton (BrownianItoIntegral μ ℱ W) where
  allEq I J := by
    have hSimple : (I.toContinuousLinearMap : _ → _) ∘ PredictableSimpleProcessL2Closure.ofSimpleL2 =
        (J.toContinuousLinearMap : _ → _) ∘ PredictableSimpleProcessL2Closure.ofSimpleL2 := by
      funext K
      obtain ⟨f, hf⟩ := K
      obtain ⟨H, hH, rfl⟩ := hf
      exact Lp.ext ((I.ae_eq_brownianElementaryIntegralAtInfinity H hH).trans
        (J.ae_eq_brownianElementaryIntegralAtInfinity H hH).symm)
    have hMap : I.toContinuousLinearMap = J.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      exact congrFun ((PredictableSimpleProcessL2Closure.denseRange_ofSimpleL2 ℱ μ).equalizer
        I.toContinuousLinearMap.continuous J.toContinuousLinearMap.continuous hSimple)
    cases I
    cases J
    cases hMap
    rfl

variable {μ : Measure Ω}

/-- If a sequence of globally square-integrable
predictable simple processes converges in the canonical closure of
`MeasureTheory.predictableSimpleProcessL2 ℱ μ`, then their terminal Brownian integrals converge
to the Brownian Itô integral of the limit closure point. -/
theorem brownianItoIntegral_tendsto_of_closureApproximation
    {ℱ : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ}
    [hIto : BrownianItoIntegral μ ℱ W]
    {Hbar : PredictableSimpleProcessL2Closure ℱ μ}
    {Hs : ℕ → MeasureTheory.PredictableSimpleProcess ℱ}
    {hHs_mem :
      ∀ n,
        MemLp (MeasureTheory.processToTimeSpaceFun (Hs n : NNReal → Ω → ℝ)) (2 : ℝ≥0∞)
          (MeasureTheory.processMeasure μ)}
    (hHs :
      Tendsto
        (fun n ↦
          PredictableSimpleProcessL2Closure.ofSimpleL2
            (predictableSimpleProcessToL2 (Hs n) (hHs_mem n)))
        atTop (nhds Hbar)) :
    Tendsto
      (fun n ↦
        hIto.toContinuousLinearMap
          (PredictableSimpleProcessL2Closure.ofSimpleL2
            (predictableSimpleProcessToL2 (Hs n) (hHs_mem n))))
      atTop (nhds (hIto.toContinuousLinearMap Hbar)) :=
  (hIto.toContinuousLinearMap.continuous.tendsto Hbar).comp hHs

/-- The finite-time Itô integral process `\tilde I^W(H)` on the canonical closure, defined by
`\tilde I_t^W(H) = I_∞^W(H^(t))`. -/
noncomputable def brownianItoIntegralTruncatedProcess
    {ℱ : Filtration NNReal mΩ} (W : NNReal → Ω → ℝ)
    [hIto : BrownianItoIntegral μ ℱ W]
    (H : PredictableSimpleProcessL2Closure ℱ μ) :
    NNReal → Ω → ℝ :=
  fun t ↦ hIto.toContinuousLinearMap
    (PredictableSimpleProcessL2Closure.cutoffBefore t H)

namespace BrownianItoIntegral

/-- The Brownian Itô interval integral `\int_s^t H_r \, dW_r` is the increment of the
truncated Itô process for finite `t`. For `t = ∞`, it is the terminal Itô integral minus
the time-`s` value of that process. -/
noncomputable def intervalIntegral
    {ℱ : Filtration NNReal mΩ} (W : NNReal → Ω → ℝ)
    [hIto : BrownianItoIntegral μ ℱ W]
    (H : PredictableSimpleProcessL2Closure ℱ μ)
    (s : NNReal) (t : ENNReal) : Ω → ℝ :=
  if t = ∞ then
    (hIto.toContinuousLinearMap H : Ω → ℝ) - brownianItoIntegralTruncatedProcess W H s
  else
    brownianItoIntegralTruncatedProcess W H t.toNNReal -
      brownianItoIntegralTruncatedProcess W H s

variable {ℱ : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ}

/-- For a finite right endpoint, the interval integral is the increment of the truncated
Brownian Itô process between `s` and `t`. -/
@[simp] theorem intervalIntegral_coe
    [BrownianItoIntegral μ ℱ W]
    (H : PredictableSimpleProcessL2Closure ℱ μ)
    (s t : NNReal) :
    intervalIntegral W H s (t : ENNReal) =
      brownianItoIntegralTruncatedProcess W H t -
        brownianItoIntegralTruncatedProcess W H s := by
  simp only [intervalIntegral, ENNReal.coe_ne_top, ite_false, ENNReal.toNNReal_coe]

/-- At the endpoint `t = ∞`, the interval integral is the terminal Brownian Itô integral
minus the time-`s` value of the truncated process. -/
@[simp] theorem intervalIntegral_top
    [hIto : BrownianItoIntegral μ ℱ W]
    (H : PredictableSimpleProcessL2Closure ℱ μ)
    (s : NNReal) :
    intervalIntegral W H s ∞ =
      (hIto.toContinuousLinearMap H : Ω → ℝ) -
        brownianItoIntegralTruncatedProcess W H s := by
  simp only [intervalIntegral, ite_true]

end BrownianItoIntegral

end ProbabilityTheory
