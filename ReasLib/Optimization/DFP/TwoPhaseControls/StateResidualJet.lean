/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.OfFunctionOperations
public import ReasLib.Optimization.DFP.TwoPhaseControls.TransverseJet

public section

/-!
# Fourth-order jets of the two-leg DFP state residual

Along the polynomial graph, subtract the degree-four models of the normalized
radius factor and the two transverse defects. The transverse defects compare
the updated state with the graph at the updated signed scale. Each residual
coordinate is fourth-order smooth at zero, and its zero finite Taylor jet
contributes to the zero jet of the product residual.
-/

noncomputable section

namespace DFP.TwoLeg.StateJetAssembly

/-- The normalized-radius, shape and high-eigenvalue residuals after subtracting their
degree-four models along the two-leg DFP graph. -/
@[expose] def jointResidual (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) : ℝ × ℝ × ℝ :=
  let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
  let y := DFP.TwoLeg.stateMap x
  let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
  (DFP.TwoLeg.radiusFactor x.1 x.2.1 x.2.2 -
      (1 + ((6 * θ.1.2 + 5 * θ.1.1 - 300) / 18) * ε ^ 3 +
        ((6 * θ.2.2 + 5 * θ.2.1 + 54) / 18) * ε ^ 4),
    y.2.1 - nextGraph.2.1 -
      (((6 * θ.1.2 - 10 * θ.1.1 + 348) / 9) * ε ^ 3 +
        ((6 * θ.2.2 - 10 * θ.2.1 - 18) / 9) * ε ^ 4),
    y.2.2 - nextGraph.2.2 - ((8 - θ.1.2) * ε ^ 3 - θ.2.2 * ε ^ 4))

/-- Evaluation of the assembled joint residual in its three scalar coordinates. -/
theorem jointResidual_apply (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) :
    jointResidual θ ε =
      let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
      let y := DFP.TwoLeg.stateMap x
      let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
      (DFP.TwoLeg.radiusFactor x.1 x.2.1 x.2.2 -
          (1 + ((6 * θ.1.2 + 5 * θ.1.1 - 300) / 18) * ε ^ 3 +
            ((6 * θ.2.2 + 5 * θ.2.1 + 54) / 18) * ε ^ 4),
        y.2.1 - nextGraph.2.1 -
          (((6 * θ.1.2 - 10 * θ.1.1 + 348) / 9) * ε ^ 3 +
            ((6 * θ.2.2 - 10 * θ.2.1 - 18) / 9) * ε ^ 4),
        y.2.2 - nextGraph.2.2 -
          ((8 - θ.1.2) * ε ^ 3 - θ.2.2 * ε ^ 4)) := by
  rfl

/-- Radius coordinate of `jointResidual`. -/
@[expose] def radiusResidual (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ → ℝ := fun ε =>
  (jointResidual θ ε).1

/-- Shape coordinate of `jointResidual`. -/
@[expose] def shapeResidual (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ → ℝ := fun ε =>
  (jointResidual θ ε).2.1

/-- High-eigenvalue coordinate of `jointResidual`. -/
@[expose] def scaleResidual (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ → ℝ := fun ε =>
  (jointResidual θ ε).2.2

/-- The joint residual is the product of its three scalar coordinates. -/
theorem jointResidual_eq_components (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) :
    jointResidual θ ε =
      (radiusResidual θ ε, shapeResidual θ ε, scaleResidual θ ε) := by
  rfl

private def graphPath (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ → ℝ × ℝ × ℝ := fun ε =>
  DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε

private def stateAndNextGraph (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun ε =>
  let y := DFP.TwoLeg.stateMap (graphPath θ ε)
  (y, DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1)

private theorem graphJetPath_analyticAt (P₃ H₃ P₄ H₄ t : ℝ) :
    AnalyticAt ℝ (fun ε : ℝ => DFP.TwoLeg.graphJetPath P₃ H₃ P₄ H₄ ε) t := by
  have hpath :
      (fun ε : ℝ => DFP.TwoLeg.graphJetPath P₃ H₃ P₄ H₄ ε) =
        (fun ε : ℝ =>
          (ε, 2 + P₃ * ε ^ 3 + P₄ * ε ^ 4,
            1 + H₃ * ε ^ 3 + H₄ * ε ^ 4)) := by
    funext ε
    exact DFP.TwoLeg.graphJetPath_apply P₃ H₃ P₄ H₄ ε
  rw [hpath]
  fun_prop

private theorem graphPath_analyticAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (graphPath θ) 0 := by
  exact graphJetPath_analyticAt _ _ _ _ _

private theorem graphPath_zero (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    graphPath θ 0 = ((0, 2, 1) : ℝ × ℝ × ℝ) := by
  rw [graphPath, DFP.TwoLeg.graphJetPath_apply]
  norm_num

private theorem radiusActual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4
      (fun ε : ℝ =>
        let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
        DFP.TwoLeg.radiusFactor x.1 x.2.1 x.2.2) 0 := by
  have houter : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ =>
        DFP.TwoLeg.radiusFactor x.1 x.2.1 x.2.2) (graphPath θ 0) := by
    rw [graphPath_zero]
    exact DFP.TwoLeg.analyticAt_radiusFactor
  have hcomp := houter.comp (x := (0 : ℝ)) (f := graphPath θ)
    (graphPath_analyticAt θ)
  simpa only [Function.comp_def, graphPath] using hcomp.contDiffAt

private theorem stateAndNextGraph_analyticAt
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (stateAndNextGraph θ) 0 := by
  let y := fun ε : ℝ => DFP.TwoLeg.stateMap (graphPath θ ε)
  have hstateAtPath : AnalyticAt ℝ DFP.TwoLeg.stateMap (graphPath θ 0) := by
    rw [graphPath_zero]
    exact DFP.TwoLeg.stateMapAnalytic
  have hy : AnalyticAt ℝ y 0 := by
    have hcomp := hstateAtPath.comp (x := (0 : ℝ)) (f := graphPath θ)
      (graphPath_analyticAt θ)
    simpa only [Function.comp_def, y] using hcomp
  have hy₁ : AnalyticAt ℝ (fun ε : ℝ => (y ε).1) 0 := by
    exact analyticAt_fst.comp (x := (0 : ℝ)) (f := y) hy
  have hnextOuter : AnalyticAt ℝ
      (fun t : ℝ => DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 t)
      ((y 0).1) := graphJetPath_analyticAt _ _ _ _ _
  have hnext : AnalyticAt ℝ
      (fun ε : ℝ =>
        DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 (y ε).1) 0 := by
    have hcomp := hnextOuter.comp (x := (0 : ℝ))
      (f := fun ε : ℝ => (y ε).1) hy₁
    simpa only [Function.comp_def] using hcomp
  unfold stateAndNextGraph
  simpa only [graphPath, y] using hy.prod hnext

private theorem stateP_analyticAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).1.2.1) 0 := by
  have hz := stateAndNextGraph_analyticAt θ
  have hy : AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).1) 0 := by
    exact analyticAt_fst.comp (x := (0 : ℝ)) hz
  exact analyticAt_fst.comp (x := (0 : ℝ))
    (analyticAt_snd.comp (x := (0 : ℝ)) hy)

private theorem nextP_analyticAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).2.2.1) 0 := by
  have hz := stateAndNextGraph_analyticAt θ
  have hnext : AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).2) 0 := by
    exact analyticAt_snd.comp (x := (0 : ℝ)) hz
  exact analyticAt_fst.comp (x := (0 : ℝ))
    (analyticAt_snd.comp (x := (0 : ℝ)) hnext)

private theorem stateH_analyticAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).1.2.2) 0 := by
  have hz := stateAndNextGraph_analyticAt θ
  have hy : AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).1) 0 := by
    exact analyticAt_fst.comp (x := (0 : ℝ)) hz
  exact analyticAt_snd.comp (x := (0 : ℝ))
    (analyticAt_snd.comp (x := (0 : ℝ)) hy)

private theorem nextH_analyticAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).2.2.2) 0 := by
  have hz := stateAndNextGraph_analyticAt θ
  have hnext : AnalyticAt ℝ (fun ε : ℝ => (stateAndNextGraph θ ε).2) 0 := by
    exact analyticAt_snd.comp (x := (0 : ℝ)) hz
  exact analyticAt_snd.comp (x := (0 : ℝ))
    (analyticAt_snd.comp (x := (0 : ℝ)) hnext)

private theorem transversePActual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4
      (fun ε : ℝ =>
        let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
        let y := DFP.TwoLeg.stateMap x
        let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
        y.2.1 - nextGraph.2.1) 0 := by
  have hfun :
      (fun ε : ℝ =>
        let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
        let y := DFP.TwoLeg.stateMap x
        let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
        y.2.1 - nextGraph.2.1) =
      (fun ε : ℝ => (stateAndNextGraph θ ε).1.2.1) -
        (fun ε : ℝ => (stateAndNextGraph θ ε).2.2.1) := by
    funext ε
    rfl
  rw [hfun]
  exact ((stateP_analyticAt θ).sub (nextP_analyticAt θ)).contDiffAt

private theorem transverseHActual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4
      (fun ε : ℝ =>
        let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
        let y := DFP.TwoLeg.stateMap x
        let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
        y.2.2 - nextGraph.2.2) 0 := by
  have hfun :
      (fun ε : ℝ =>
        let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
        let y := DFP.TwoLeg.stateMap x
        let nextGraph := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 y.1
        y.2.2 - nextGraph.2.2) =
      (fun ε : ℝ => (stateAndNextGraph θ ε).1.2.2) -
        (fun ε : ℝ => (stateAndNextGraph θ ε).2.2.2) := by
    funext ε
    rfl
  rw [hfun]
  exact ((stateH_analyticAt θ).sub (nextH_analyticAt θ)).contDiffAt

/-- The radius residual is `C⁴` at the jet base point `ε = 0`. -/
theorem radiusResidual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4 (radiusResidual θ) 0 := by
  have hpolynomial : ContDiffAt ℝ 4
      (fun ε : ℝ =>
        1 + ((6 * θ.1.2 + 5 * θ.1.1 - 300) / 18) * ε ^ 3 +
          ((6 * θ.2.2 + 5 * θ.2.1 + 54) / 18) * ε ^ 4) 0 := by
    fun_prop
  unfold radiusResidual
  simpa only [jointResidual] using
    (radiusActual_contDiffAt θ).sub hpolynomial

/-- The shape residual is `C⁴` at the jet base point `ε = 0`. -/
theorem shapeResidual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4 (shapeResidual θ) 0 := by
  have hpolynomial : ContDiffAt ℝ 4
      (fun ε : ℝ =>
        ((6 * θ.1.2 - 10 * θ.1.1 + 348) / 9) * ε ^ 3 +
          ((6 * θ.2.2 - 10 * θ.2.1 - 18) / 9) * ε ^ 4) 0 := by
    fun_prop
  unfold shapeResidual
  simpa only [jointResidual] using
    (transversePActual_contDiffAt θ).sub hpolynomial

/-- The high-eigenvalue residual is `C⁴` at the jet base point `ε = 0`. -/
theorem scaleResidual_contDiffAt (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiffAt ℝ 4 (scaleResidual θ) 0 := by
  have hpolynomial : ContDiffAt ℝ 4
      (fun ε : ℝ => (8 - θ.1.2) * ε ^ 3 - θ.2.2 * ε ^ 4) 0 := by
    fun_prop
  unfold scaleResidual
  simpa only [jointResidual] using
    (transverseHActual_contDiffAt θ).sub hpolynomial

/-- At zero, the order-four jet of the joint residual vanishes if the radius, shape
and high-eigenvalue residuals each have zero order-four jet there. -/
theorem jointResidualJet_of_componentJets
    (θ : (ℝ × ℝ) × (ℝ × ℝ))
    (hr : FiniteTaylorJet.ofFunction ℝ 4 (radiusResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0)
    (hp : FiniteTaylorJet.ofFunction ℝ 4 (shapeResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0)
    (hh : FiniteTaylorJet.ofFunction ℝ 4 (scaleResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0) :
    FiniteTaylorJet.ofFunction ℝ 4 (jointResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4
        (fun _ : ℝ => ((0, 0, 0) : ℝ × ℝ × ℝ)) 0 := by
  have htransverseCont :=
    (shapeResidual_contDiffAt θ).prodMk (scaleResidual_contDiffAt θ)
  have htransverse := FiniteTaylorJet.ofFunction_prodMk_eq_zero
    (shapeResidual_contDiffAt θ) (scaleResidual_contDiffAt θ) hp hh
  have hjoint := FiniteTaylorJet.ofFunction_prodMk_eq_zero
    (radiusResidual_contDiffAt θ) htransverseCont hr htransverse
  have hremainder : jointResidual θ = fun ε : ℝ =>
      (radiusResidual θ ε, shapeResidual θ ε, scaleResidual θ ε) := by
    funext ε
    exact jointResidual_eq_components θ ε
  rw [hremainder]
  exact hjoint

/-- The normalized radius agrees with its polynomial model through order four at zero,
so the radius residual has zero order-four jet. -/
theorem radiusResidual_zeroJet (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    FiniteTaylorJet.ofFunction ℝ 4 (radiusResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0 := by
  have h := FiniteTaylorJet.ofFunction_sub_eq_zero_of_eq
    (radiusActual_contDiffAt θ)
    (by fun_prop : ContDiffAt ℝ 4
      (fun ε : ℝ =>
        1 + ((6 * θ.1.2 + 5 * θ.1.1 - 300) / 18) * ε ^ 3 +
          ((6 * θ.2.2 + 5 * θ.2.1 + 54) / 18) * ε ^ 4) 0)
    (DFP.TwoLeg.weightedNormalizedRadiusJet θ.1.1 θ.1.2 θ.2.1 θ.2.2)
  unfold radiusResidual
  simpa only [jointResidual] using h

/-- The transverse shape defect agrees with its polynomial model through order four at zero,
so the shape residual has zero order-four jet. -/
theorem shapeResidual_zeroJet (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    FiniteTaylorJet.ofFunction ℝ 4 (shapeResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0 := by
  have h := FiniteTaylorJet.ofFunction_sub_eq_zero_of_eq
    (transversePActual_contDiffAt θ)
    (by fun_prop : ContDiffAt ℝ 4
      (fun ε : ℝ =>
        ((6 * θ.1.2 - 10 * θ.1.1 + 348) / 9) * ε ^ 3 +
          ((6 * θ.2.2 - 10 * θ.2.1 - 18) / 9) * ε ^ 4) 0)
    (DFP.TwoLeg.weightedTransversePDefectJet θ.1.1 θ.1.2 θ.2.1 θ.2.2)
  unfold shapeResidual
  simpa only [jointResidual] using h

/-- The transverse high-eigenvalue defect agrees with its polynomial model through order four
at zero, so the scale residual has zero order-four jet. -/
theorem scaleResidual_zeroJet (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    FiniteTaylorJet.ofFunction ℝ 4 (scaleResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4 (fun _ : ℝ => (0 : ℝ)) 0 := by
  have h := FiniteTaylorJet.ofFunction_sub_eq_zero_of_eq
    (transverseHActual_contDiffAt θ)
    (by fun_prop : ContDiffAt ℝ 4
      (fun ε : ℝ => (8 - θ.1.2) * ε ^ 3 - θ.2.2 * ε ^ 4) 0)
    (DFP.TwoLeg.weightedTransverseHDefectJet θ.1.1 θ.1.2 θ.2.1 θ.2.2)
  unfold scaleResidual
  simpa only [jointResidual] using h

/-- For every choice of cubic and quartic graph coefficients, the joint state residual
has zero order-four jet at zero, as do all three scalar coordinates. -/
theorem weightedJointResidualJet (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    FiniteTaylorJet.ofFunction ℝ 4 (jointResidual θ) 0 =
      FiniteTaylorJet.ofFunction ℝ 4
        (fun _ : ℝ => ((0, 0, 0) : ℝ × ℝ × ℝ)) 0 := by
  exact jointResidualJet_of_componentJets θ
    (radiusResidual_zeroJet θ) (shapeResidual_zeroJet θ) (scaleResidual_zeroJet θ)

end DFP.TwoLeg.StateJetAssembly
