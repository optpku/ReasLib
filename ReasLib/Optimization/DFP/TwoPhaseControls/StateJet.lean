/-
Source: https://github.com/imathwy/DFP_wolfe_local
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.StateResidualJet
public import ReasLib.Analysis.Asymptotics.UniformRemainder
public import ReasLib.LinearAlgebra.Matrix.RealSymmetric2
public import ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
public import ReasLib.Optimization.DFP.TwoPhaseControls.GraphJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap
public import Mathlib.Topology.MetricSpace.ProperSpace
import ReasLib.Analysis.Asymptotics.UniformRemainder.ContinuousLinearMap
import ReasLib.Analysis.Normed.CompactFiber
import ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg.Analyticity
import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.UniformZeroJet
import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.Analyticity
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Uniform fourth-order jets of the two-leg DFP state map

The joint residual subtracts fourth-order models from the normalized radius
factor and the two transverse defects. The defects compare the updated state
with the graph evaluated at the updated signed scale. The residual is jointly
analytic in the graph coefficients and scale near zero scale.
On each closed coefficient ball, a single scale neighborhood keeps all thirteen
regularity factors uniformly positive and gives a uniform fifth-order Taylor
remainder. Projecting to the two transverse coordinates retains the remainder bound.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/StateJet.lean
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.TwoLeg.StateJet

/-- The thirteen scalar factors whose positivity gives a common regularity
domain for both factored legs and the signed square-root update. -/
@[expose] def domainFactors (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) : Fin 13 → ℝ :=
  let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
  let p := x.2.1
  let h := x.2.2
  let B₁ := 1 + 2 * ε ^ 3 + ε ^ 4
  let C₁ := (1 + ε ^ 3) ^ 2 + p * ε ^ 6 * (1 + ε) ^ 2
  let metric₁ := DFP.FirstLeg.outputMetric ε p h
  let spectral₁ := DFP.FirstLeg.spectralFactors ε p h
  let gradient₁ := DFP.FirstLeg.gradientFactors ε p h
  let L := spectral₁.1
  let H := spectral₁.2
  let Q := gradient₁.1
  let U := gradient₁.2
  let w₁ := ε * L * Q - 2 * H * U
  let w₂ := H * U - 2 * ε ^ 3 * L * Q
  let beta := ε ^ 3 * L * Q * w₁ + H * U * w₂
  let gamma := ε ^ 6 * L * w₁ ^ 2 + H * w₂ ^ 2
  let metric₂ := DFP.SecondLeg.outputMetric ε p h
  let spectral₂ := DFP.SecondLeg.spectralFactors ε p h
  let gradient₂ := DFP.SecondLeg.gradientFactors ε p h
  ![B₁, C₁,
    RealSymmetric2.high (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
    RealSymmetric2.lowDenom (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
    spectral₁.2 * gradient₁.2, spectral₁.1 * gradient₁.1 ^ 2,
    beta, gamma,
    RealSymmetric2.high (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
    RealSymmetric2.lowDenom (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
    spectral₂.2 * gradient₂.2, spectral₂.1 * gradient₂.1 ^ 2,
    DFP.TwoLeg.radiusFactor ε p h]

/-- Evaluation of the ordered vector of regularity factors. -/
theorem domainFactors_apply (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) (i : Fin 13) :
    domainFactors θ ε i =
      (let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
       let p := x.2.1
       let h := x.2.2
       let B₁ := 1 + 2 * ε ^ 3 + ε ^ 4
       let C₁ := (1 + ε ^ 3) ^ 2 + p * ε ^ 6 * (1 + ε) ^ 2
       let metric₁ := DFP.FirstLeg.outputMetric ε p h
       let spectral₁ := DFP.FirstLeg.spectralFactors ε p h
       let gradient₁ := DFP.FirstLeg.gradientFactors ε p h
       let L := spectral₁.1
       let H := spectral₁.2
       let Q := gradient₁.1
       let U := gradient₁.2
       let w₁ := ε * L * Q - 2 * H * U
       let w₂ := H * U - 2 * ε ^ 3 * L * Q
       let beta := ε ^ 3 * L * Q * w₁ + H * U * w₂
       let gamma := ε ^ 6 * L * w₁ ^ 2 + H * w₂ ^ 2
       let metric₂ := DFP.SecondLeg.outputMetric ε p h
       let spectral₂ := DFP.SecondLeg.spectralFactors ε p h
       let gradient₂ := DFP.SecondLeg.gradientFactors ε p h
       ![B₁, C₁,
         RealSymmetric2.high (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
         RealSymmetric2.lowDenom (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
         spectral₁.2 * gradient₁.2, spectral₁.1 * gradient₁.1 ^ 2,
         beta, gamma,
         RealSymmetric2.high (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
         RealSymmetric2.lowDenom (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
         spectral₂.2 * gradient₂.2, spectral₂.1 * gradient₂.1 ^ 2,
         DFP.TwoLeg.radiusFactor ε p h] i) := by
  rfl

/-- The polynomial graph with its original coefficients evaluated at the signed scale
returned by the state map along the initial graph path. -/
def nextGraphJetPath
    (z : GraphJetCoeffs × ℝ) : ℝ × ℝ × ℝ :=
  let y := DFP.TwoLeg.stateMap (jointGraphJetPath z)
  DFP.TwoLeg.graphJetPath
    z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 y.1

/-- Evaluating the graph at the updated signed scale keeps all four coefficients fixed. -/
theorem nextGraphJetPath_apply (z : GraphJetCoeffs × ℝ) :
    nextGraphJetPath z =
      DFP.TwoLeg.graphJetPath
        z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1 := by
  rfl

/-- The state along the polynomial graph is jointly analytic in the coefficients and signed scale
at zero scale for every coefficient tuple. -/
theorem stateAlongGraph_analyticAt
    (θ : GraphJetCoeffs) :
    AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ =>
      DFP.TwoLeg.stateMap (jointGraphJetPath z)) (θ, 0) := by
  have houter := DFP.TwoLeg.stateMapAnalytic
  rw [← jointGraphJetPath_zero θ] at houter
  simpa only [Function.comp_def] using houter.comp
    (jointGraphJetPath_analyticAt θ)

/-- The graph rebuilt at the updated signed scale is jointly analytic in the coefficients
and original scale at zero original scale for every coefficient tuple. -/
theorem nextGraphJetPath_analyticAt
    (θ : GraphJetCoeffs) :
    AnalyticAt ℝ nextGraphJetPath (θ, 0) := by
  have hθ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1) (θ, 0) :=
    analyticAt_fst
  have hθ₁ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ
  have hθ₂ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ
  have hP₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ₁
  have hH₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ₁
  have hP₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.1) (θ, 0) :=
    analyticAt_fst.comp hθ₂
  have hH₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.2) (θ, 0) :=
    analyticAt_snd.comp hθ₂
  have hstate := stateAlongGraph_analyticAt θ
  have hε : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1) (θ, 0) :=
    analyticAt_fst.comp hstate
  have hp : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        2 + z.1.1.1 *
            (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1 ^ 3 +
          z.1.2.1 *
            (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1 ^ 4) (θ, 0) := by
    fun_prop
  have hh : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        1 + z.1.1.2 *
            (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1 ^ 3 +
          z.1.2.2 *
            (DFP.TwoLeg.stateMap (jointGraphJetPath z)).1 ^ 4) (θ, 0) := by
    fun_prop
  apply (hε.prod (hp.prod hh)).congr
  filter_upwards [] with z
  rfl

/-- The full residual is jointly analytic in the graph coefficients and signed scale
at zero scale for every coefficient tuple. -/
theorem jointResidual_analyticAt
    (θ : GraphJetCoeffs) :
    AnalyticAt ℝ (Function.uncurry DFP.TwoLeg.StateJetAssembly.jointResidual) (θ, 0) := by
  have hpath := jointGraphJetPath_analyticAt θ
  have hstate := stateAlongGraph_analyticAt θ
  have hnext := nextGraphJetPath_analyticAt θ
  have hradius : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        DFP.TwoLeg.radiusFactor
          (jointGraphJetPath z).1
          (jointGraphJetPath z).2.1
          (jointGraphJetPath z).2.2) (θ, 0) := by
    have houter := DFP.TwoLeg.analyticAt_radiusFactor
    rw [← jointGraphJetPath_zero θ] at houter
    simpa only [Function.comp_def] using houter.comp hpath
  have hstateP : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (DFP.TwoLeg.stateMap (jointGraphJetPath z)).2.1) (θ, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp hstate)
  have hstateH : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (DFP.TwoLeg.stateMap (jointGraphJetPath z)).2.2) (θ, 0) :=
    analyticAt_snd.comp (analyticAt_snd.comp hstate)
  have hnextP : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (nextGraphJetPath z).2.1) (θ, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp hnext)
  have hnextH : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (nextGraphJetPath z).2.2) (θ, 0) :=
    analyticAt_snd.comp (analyticAt_snd.comp hnext)
  have hθ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1) (θ, 0) :=
    analyticAt_fst
  have hθ₁ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ
  have hθ₂ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ
  have hP₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.1) (θ, 0) :=
    analyticAt_fst.comp hθ₁
  have hH₃ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.1.2) (θ, 0) :=
    analyticAt_snd.comp hθ₁
  have hP₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.1) (θ, 0) :=
    analyticAt_fst.comp hθ₂
  have hH₄ : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.1.2.2) (θ, 0) :=
    analyticAt_snd.comp hθ₂
  have hε : AnalyticAt ℝ (fun z : GraphJetCoeffs × ℝ => z.2) (θ, 0) :=
    analyticAt_snd
  have htargetR : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        1 + ((6 * z.1.1.2 + 5 * z.1.1.1 - 300) / 18) * z.2 ^ 3 +
          ((6 * z.1.2.2 + 5 * z.1.2.1 + 54) / 18) * z.2 ^ 4) (θ, 0) := by
    fun_prop
  have htargetP : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        ((6 * z.1.1.2 - 10 * z.1.1.1 + 348) / 9) * z.2 ^ 3 +
          ((6 * z.1.2.2 - 10 * z.1.2.1 - 18) / 9) * z.2 ^ 4) (θ, 0) := by
    fun_prop
  have htargetH : AnalyticAt ℝ
      (fun z : GraphJetCoeffs × ℝ =>
        (8 - z.1.1.2) * z.2 ^ 3 - z.1.2.2 * z.2 ^ 4) (θ, 0) := by
    fun_prop
  have hassembled :=
    (hradius.sub htargetR).prod
      ((hstateP.sub hnextP).sub htargetP |>.prod
        ((hstateH.sub hnextH).sub htargetH))
  apply hassembled.congr
  filter_upwards [] with z
  change _ = DFP.TwoLeg.StateJetAssembly.jointResidual z.1 z.2
  rw [DFP.TwoLeg.StateJetAssembly.jointResidual_apply]
  rfl

/-- The joint residual is five times continuously differentiable in the coefficients and
signed scale at zero scale for every coefficient tuple. -/
theorem jointResidual_contDiffAt_five
    (θ : GraphJetCoeffs) :
    ContDiffAt ℝ 5 (Function.uncurry DFP.TwoLeg.StateJetAssembly.jointResidual) (θ, 0) :=
  (jointResidual_analyticAt θ).contDiffAt

/-- The joint residual has a uniform fifth-order bound on every compact coefficient ball. -/
theorem remainder_uniform_orderFive (B : ℝ) :
    ∃ C > 0, ∃ δ > 0,
      ∀ θ ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B,
        ∀ ε : ℝ, |ε| < δ →
          ‖DFP.TwoLeg.StateJetAssembly.jointResidual θ ε‖ ≤ C * |ε| ^ (5 : ℕ) := by
  apply FiniteTaylorJet.uniform_orderFive_bound_of_zero_fourJet
    DFP.TwoLeg.StateJetAssembly.jointResidual (Metric.closedBall (0 : GraphJetCoeffs) B)
    (isCompact_closedBall _ _)
  · intro θ hθ
    exact jointResidual_contDiffAt_five θ
  · intro θ hθ
    exact DFP.TwoLeg.StateJetAssembly.weightedJointResidualJet θ

/-- Low-eigenvalue denominators remain continuous after composition with a continuous
three-entry symmetric-matrix path. -/
private theorem stateJetLowDenom_comp_continuousAt
    {α : Type*} [TopologicalSpace α] (f : α → ℝ × ℝ × ℝ) {x : α}
    (hf : ContinuousAt f x) :
    ContinuousAt (fun y => RealSymmetric2.lowDenom (f y).1 (f y).2.1 (f y).2.2) x :=
  RealSymmetric2.continuous_lowDenom.continuousAt.comp hf

/-- Every output-metric entry stays continuous after composition with a graph coefficient path. -/
private theorem stateJetMetricEntry_continuousAt
    (θ : GraphJetCoeffs) (first : Bool) (i j : Fin 2) :
    ContinuousAt
      (fun z : GraphJetCoeffs × ℝ =>
        if first then
          DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
            (jointGraphJetPath z).2.1
            (jointGraphJetPath z).2.2 i j
        else
          DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
            (jointGraphJetPath z).2.1
            (jointGraphJetPath z).2.2 i j) (θ, 0) := by
  classical
  by_cases hfirst : first
  · subst hfirst
    have houter := DFP.FirstLeg.outputMetricEntry_analyticAt i j
    rw [← jointGraphJetPath_zero θ] at houter
    have h := houter.comp (jointGraphJetPath_analyticAt θ)
    simpa [Function.comp_def] using h.continuousAt
  · simp only [Bool.not_eq_true] at hfirst
    have houter := DFP.SecondLeg.outputMetricEntry_analyticAt i j
    rw [← jointGraphJetPath_zero θ] at houter
    have h := houter.comp (jointGraphJetPath_analyticAt θ)
    simpa [Function.comp_def, hfirst] using h.continuousAt

/-- The first-leg factor triple varies continuously along every graph-jet path at zero scale. -/
private theorem stateJetFirstFactors_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt
      (fun z : GraphJetCoeffs × ℝ => DFP.FirstLeg.factors
        (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2) (θ, 0) := by
  have houter := DFP.FirstLeg.factorsAnalytic
  rw [← jointGraphJetPath_zero θ] at houter
  exact (houter.comp (jointGraphJetPath_analyticAt θ)).continuousAt

/-- The second-leg factor triple varies continuously along every graph-jet path at zero scale. -/
private theorem stateJetSecondFactors_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt
      (fun z : GraphJetCoeffs × ℝ => DFP.SecondLeg.factors
        (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2) (θ, 0) := by
  have houter := DFP.SecondLeg.factorsAnalytic
  rw [← jointGraphJetPath_zero θ] at houter
  exact (houter.comp (jointGraphJetPath_analyticAt θ)).continuousAt

/-- The first-leg high eigenvalue factor is continuous along every graph-jet path at zero scale. -/
private theorem stateJetFirstHigh_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt (fun z : GraphJetCoeffs × ℝ => RealSymmetric2.high
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0)
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1)
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)) (θ, 0) := by
  exact RealSymmetric2.continuous_high.continuousAt.comp
    ((stateJetMetricEntry_continuousAt θ true 0 0).prodMk
      ((stateJetMetricEntry_continuousAt θ true 0 1).prodMk
        (stateJetMetricEntry_continuousAt θ true 1 1)))

/-- The first-leg low-eigenvalue denominator is continuous along every graph-jet path at zero scale. -/
private theorem stateJetFirstLowDenom_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt (fun z : GraphJetCoeffs × ℝ => RealSymmetric2.lowDenom
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0)
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1)
      (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)) (θ, 0) := by
  let f : GraphJetCoeffs × ℝ → ℝ × ℝ × ℝ := fun z =>
    (DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
      (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0,
      DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1,
      DFP.FirstLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)
  have hf : ContinuousAt f (θ, 0) :=
    (stateJetMetricEntry_continuousAt θ true 0 0).prodMk
      ((stateJetMetricEntry_continuousAt θ true 0 1).prodMk
        (stateJetMetricEntry_continuousAt θ true 1 1))
  simpa only [f] using stateJetLowDenom_comp_continuousAt f hf

/-- The second-leg high eigenvalue factor is continuous along every graph-jet path at zero scale. -/
private theorem stateJetSecondHigh_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt (fun z : GraphJetCoeffs × ℝ => RealSymmetric2.high
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0)
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1)
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)) (θ, 0) := by
  exact RealSymmetric2.continuous_high.continuousAt.comp
    ((stateJetMetricEntry_continuousAt θ false 0 0).prodMk
      ((stateJetMetricEntry_continuousAt θ false 0 1).prodMk
        (stateJetMetricEntry_continuousAt θ false 1 1)))

/-- The second-leg low-eigenvalue denominator is continuous along every graph-jet path at zero scale. -/
private theorem stateJetSecondLowDenom_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt (fun z : GraphJetCoeffs × ℝ => RealSymmetric2.lowDenom
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0)
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1)
      (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)) (θ, 0) := by
  let f : GraphJetCoeffs × ℝ → ℝ × ℝ × ℝ := fun z =>
    (DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
      (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 0,
      DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 0 1,
      DFP.SecondLeg.outputMetric (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1 (jointGraphJetPath z).2.2 1 1)
  have hf : ContinuousAt f (θ, 0) :=
    (stateJetMetricEntry_continuousAt θ false 0 0).prodMk
      ((stateJetMetricEntry_continuousAt θ false 0 1).prodMk
        (stateJetMetricEntry_continuousAt θ false 1 1))
  simpa only [f] using stateJetLowDenom_comp_continuousAt f hf

/-- The radius factor is continuous along every graph-jet path at zero scale. -/
private theorem stateJetRadiusFactor_continuousAt
    (θ : GraphJetCoeffs) :
    ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      DFP.TwoLeg.radiusFactor (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2) (θ, 0) := by
  have houter := DFP.TwoLeg.analyticAt_radiusFactor
  rw [← jointGraphJetPath_zero θ] at houter
  exact (houter.comp (jointGraphJetPath_analyticAt θ)).continuousAt

/-- Every one of the thirteen regularity factors is continuous along the joint graph path at
zero scale. -/
theorem domainFactors_continuousAt
    (θ : GraphJetCoeffs) (i : Fin 13) :
    ContinuousAt
      (fun z : GraphJetCoeffs × ℝ => domainFactors z.1 z.2 i)
      (θ, 0) := by
  have hfirst := stateJetFirstFactors_continuousAt θ
  have hsecond := stateJetSecondFactors_continuousAt θ
  have hhigh₁ := stateJetFirstHigh_continuousAt θ
  have hlow₁ := stateJetFirstLowDenom_continuousAt θ
  have hhigh₂ := stateJetSecondHigh_continuousAt θ
  have hlow₂ := stateJetSecondLowDenom_continuousAt θ
  have hradius := stateJetRadiusFactor_continuousAt θ
  have hL₁ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.FirstLeg.spectralFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).1) (θ, 0) := by
    have hfac := hfirst
    have hspectral := continuousAt_fst.comp hfac
    have h := continuousAt_fst.comp hspectral
    simpa only [DFP.FirstLeg.factors, Function.comp_def] using h
  have hH₁ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.FirstLeg.spectralFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).2) (θ, 0) := by
    have hfac := hfirst
    have hspectral := continuousAt_fst.comp hfac
    have h := continuousAt_snd.comp hspectral
    simpa only [DFP.FirstLeg.factors, Function.comp_def] using h
  have hQ₁ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.FirstLeg.gradientFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).1) (θ, 0) := by
    have hfac := hfirst
    have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
    have h := continuousAt_fst.comp hgradient
    simpa only [DFP.FirstLeg.factors, Function.comp_def] using h
  have hU₁ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.FirstLeg.gradientFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).2) (θ, 0) := by
    have hfac := hfirst
    have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
    have h := continuousAt_snd.comp hgradient
    simpa only [DFP.FirstLeg.factors, Function.comp_def] using h
  have hL₂ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.SecondLeg.spectralFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).1) (θ, 0) := by
    have hfac := hsecond
    have hspectral := continuousAt_fst.comp hfac
    have h := continuousAt_fst.comp hspectral
    simpa only [DFP.SecondLeg.factors, Function.comp_def] using h
  have hH₂ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.SecondLeg.spectralFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).2) (θ, 0) := by
    have hfac := hsecond
    have hspectral := continuousAt_fst.comp hfac
    have h := continuousAt_snd.comp hspectral
    simpa only [DFP.SecondLeg.factors, Function.comp_def] using h
  have hQ₂ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.SecondLeg.gradientFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).1) (θ, 0) := by
    have hfac := hsecond
    have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
    have h := continuousAt_fst.comp hgradient
    simpa only [DFP.SecondLeg.factors, Function.comp_def] using h
  have hU₂ : ContinuousAt (fun z : GraphJetCoeffs × ℝ =>
      (DFP.SecondLeg.gradientFactors (jointGraphJetPath z).1
        (jointGraphJetPath z).2.1
        (jointGraphJetPath z).2.2).2) (θ, 0) := by
    have hfac := hsecond
    have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
    have h := continuousAt_snd.comp hgradient
    simpa only [DFP.SecondLeg.factors, Function.comp_def] using h
  have hε : ContinuousAt (fun z : GraphJetCoeffs × ℝ => z.2) (θ, 0) :=
    continuousAt_snd
  fin_cases i <;>
    simp only [domainFactors, DFP.TwoLeg.graphJetPath] <;>
    dsimp [jointGraphJetPath]
  · fun_prop
  · fun_prop
  · simpa only [Function.comp_apply, jointGraphJetPath,
      DFP.TwoLeg.graphJetPath] using hhigh₁
  · simpa only [Function.comp_apply, jointGraphJetPath,
      DFP.TwoLeg.graphJetPath] using hlow₁
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · simpa only [Function.comp_apply, jointGraphJetPath,
      DFP.TwoLeg.graphJetPath] using hhigh₂
  · simpa only [Function.comp_apply, jointGraphJetPath,
      DFP.TwoLeg.graphJetPath] using hlow₂
  · fun_prop
  · fun_prop
  · simpa only [Function.comp_apply, jointGraphJetPath,
      DFP.TwoLeg.graphJetPath] using hradius

/-- At zero scale the graph path is independent of the coefficients, so every
regularity factor has the same value as at zero coefficients. -/
private theorem domainFactors_zero_eq_at_zero (θ : GraphJetCoeffs) (i : Fin 13) :
    domainFactors θ 0 i = domainFactors 0 0 i := by
  simp only [domainFactors_apply, DFP.TwoLeg.graphJetPath_apply,
    show (0 : ℝ) ^ 3 = 0 by norm_num, show (0 : ℝ) ^ 4 = 0 by norm_num,
    mul_zero, add_zero]

/-- Each of the thirteen regularity factors is strictly positive at zero scale,
for every coefficient tuple. -/
theorem domainFactors_zero_pos (θ : GraphJetCoeffs) (i : Fin 13) :
    0 < domainFactors θ 0 i := by
  rw [domainFactors_zero_eq_at_zero θ i]
  have hspectral₁ : DFP.FirstLeg.spectralFactors 0 2 1 = (2, 1) :=
    congrArg Prod.fst DFP.FirstLeg.factorsBase
  have hgradient₁ : DFP.FirstLeg.gradientFactors 0 2 1 = (1, 1) :=
    congrArg (fun x ↦ x.2.1) DFP.FirstLeg.factorsBase
  have hspectral₂ : DFP.SecondLeg.spectralFactors 0 2 1 = (2, 1) :=
    congrArg Prod.fst DFP.SecondLeg.factorsBase
  have hgradient₂ : DFP.SecondLeg.gradientFactors 0 2 1 = (1, 2) :=
    congrArg (fun x ↦ x.2.1) DFP.SecondLeg.factorsBase
  fin_cases i <;>
    norm_num [domainFactors_apply, DFP.TwoLeg.graphJetPath_apply,
      hspectral₁, hgradient₁, hspectral₂, hgradient₂, DFP.TwoLeg.radiusFactor_base,
      DFP.FirstLeg.outputMetric, DFP.SecondLeg.outputMetric,
      RealSymmetric2.high_apply, RealSymmetric2.lowDenom_apply,
      RealSymmetric2.low_apply, RealSymmetric2.gap_apply]

/-- On a closed coefficient ball of nonnegative radius, all thirteen regularity factors
share a positive lower bound at sufficiently small signed scales. -/
theorem exists_pos_le_domainFactors_near_zero
    (B : ℝ) (_hB : 0 ≤ B) :
    ∃ m > 0, ∃ δ > 0,
      ∀ θ ∈ Metric.closedBall (0 : GraphJetCoeffs) B,
        ∀ i : Fin 13, ∀ ε : ℝ, |ε| < δ → m ≤ domainFactors θ ε i := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (domainFactors 0 0)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 13)).Nonempty)
  let m : ℝ := domainFactors 0 0 j / 2
  have hm : 0 < m := half_pos (domainFactors_zero_pos 0 j)
  have hlt (θ : GraphJetCoeffs) (i : Fin 13) : m < domainFactors θ 0 i := by
    rw [domainFactors_zero_eq_at_zero θ i]
    exact (half_lt_self (domainFactors_zero_pos 0 j)).trans_le (hj i (Finset.mem_univ i))
  have hK : IsCompact (Metric.closedBall (0 : GraphJetCoeffs) B) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hbound⟩ := hK.exists_pos_forall_of_eventually_nhds_zero
    (P := fun ε θ ↦ ∀ i : Fin 13, m < domainFactors θ ε i) (by
      intro θ _
      apply Filter.eventually_all.mpr
      intro i
      have hswap : ContinuousAt
          (Prod.swap : ℝ × GraphJetCoeffs → GraphJetCoeffs × ℝ) (0, θ) :=
        continuous_swap.continuousAt
      have hcont : ContinuousAt
          (fun z : ℝ × GraphJetCoeffs ↦ domainFactors z.2 z.1 i) (0, θ) :=
        ContinuousAt.comp
          (f := Prod.swap) (g := fun z : GraphJetCoeffs × ℝ ↦ domainFactors z.1 z.2 i)
          (x := ((0, θ) : ℝ × GraphJetCoeffs))
          (domainFactors_continuousAt θ i) hswap
      exact continuousAt_const.eventually_lt hcont (hlt θ i))
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro θ hθ i ε hε
  exact (hbound θ hθ ε (by simpa only [Real.norm_eq_abs] using hε) i).le

/-- On every bounded coefficient ball, one radius simultaneously controls all
three order-five residuals and keeps every regularity factor uniformly positive. -/
theorem stateJetsCommonDomain (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ m > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ θ ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B,
        ∀ ε : ℝ, |ε| < δ →
          ‖DFP.TwoLeg.StateJetAssembly.jointResidual θ ε‖ ≤ C * |ε| ^ 5 ∧
            ∀ i : Fin 13, m ≤ domainFactors θ ε i := by
  obtain ⟨C, hC, δr, hδr, hr⟩ := remainder_uniform_orderFive B
  obtain ⟨m, hm, δp, hδp, hp⟩ :=
    exists_pos_le_domainFactors_near_zero B hB
  let δ : ℝ := min δr (min δp (1 / 8))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδr (lt_min hδp (by norm_num))
  have hδquarter : δ < 1 / 4 := by
    have hδeighth : δ ≤ 1 / 8 := by
      dsimp only [δ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨C, hC, m, hm, δ, ⟨hδ, hδquarter⟩, ?_⟩
  intro θ hθ ε hε
  have hεr : |ε| < δr := lt_of_lt_of_le hε (by
    dsimp only [δ]
    exact min_le_left _ _)
  have hεp : |ε| < δp := lt_of_lt_of_le hε (by
    dsimp only [δ]
    exact (min_le_right _ _).trans (min_le_left _ _))
  exact ⟨hr θ hθ ε hεr, fun i => hp θ hθ i ε hεp⟩

/-- The joint bound part of a common-domain certificate is a uniform remainder estimate. -/
theorem uniformRemainderOn_of_commonDomain
    {B C m δ : ℝ} (hδ : 0 < δ)
    (hcommon :
      ∀ θ ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B,
        ∀ ε : ℝ, |ε| < δ →
          ‖DFP.TwoLeg.StateJetAssembly.jointResidual θ ε‖ ≤ C * |ε| ^ 5 ∧
            ∀ i : Fin 13, m ≤ domainFactors θ ε i) :
    Asymptotics.IsUniformRemainderOn DFP.TwoLeg.StateJetAssembly.jointResidual
      (Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B) C 5 := by
  apply Asymptotics.IsUniformRemainderOn.of_bound hδ
  intro θ hθ ε hε
  have hpow : |ε| ^ (5 : ℝ) = |ε| ^ (5 : ℕ) :=
    Real.rpow_natCast |ε| 5
  rw [hpow]
  exact (hcommon θ hθ ε hε).1

/-- The joint state-jet residual has a uniform order-five remainder on every
closed ball of graph coefficients. -/
theorem uniformRemainderOn (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0,
      Asymptotics.IsUniformRemainderOn DFP.TwoLeg.StateJetAssembly.jointResidual
        (Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B) C 5 := by
  obtain ⟨C, hC, m, hm, δ, hδ, hcommon⟩ := stateJetsCommonDomain B hB
  exact ⟨C, hC, uniformRemainderOn_of_commonDomain hδ.1 hcommon⟩

/-- The transverse pair obtained by dropping the radius component of the joint state residual. -/
def transverseRemainder (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) : ℝ × ℝ :=
  let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
  let y := DFP.TwoLeg.stateMap x
  let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
  (y.2.1 - nextGraph.2.1 -
      (((6 * θ.1.2 - 10 * θ.1.1 + 348) / 9) * ε ^ 3 +
        ((6 * θ.2.2 - 10 * θ.2.1 - 18) / 9) * ε ^ 4),
    y.2.2 - nextGraph.2.2 -
      ((8 - θ.1.2) * ε ^ 3 - θ.2.2 * ε ^ 4))

/-- The transverse remainder is exactly the second projection of the joint state remainder. -/
theorem transverseRemainder_eq_snd
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) :
    transverseRemainder θ ε = (DFP.TwoLeg.StateJetAssembly.jointResidual θ ε).2 := by
  rw [DFP.TwoLeg.StateJetAssembly.jointResidual_apply]
  rfl

/-- A uniform joint state-remainder bound gives the same bound for its transverse pair. -/
theorem transverseRemainder_uniform_of_state
    {s : Set ((ℝ × ℝ) × (ℝ × ℝ))} {C : ℝ}
    (hR : Asymptotics.IsUniformRemainderOn DFP.TwoLeg.StateJetAssembly.jointResidual s C 5) :
    Asymptotics.IsUniformRemainderOn transverseRemainder s C 5 := by
  have hfun : transverseRemainder = fun θ ε => (DFP.TwoLeg.StateJetAssembly.jointResidual θ ε).2 := by
    funext θ ε
    exact transverseRemainder_eq_snd θ ε
  rw [hfun]
  exact Asymptotics.IsUniformRemainderOn.snd hR

end DFP.TwoLeg.StateJet
