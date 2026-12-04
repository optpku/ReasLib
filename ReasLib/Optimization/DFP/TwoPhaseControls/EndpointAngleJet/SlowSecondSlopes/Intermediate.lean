/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.CrossDerivative
public import ReasLib.Optimization.DFP.TwoPhaseControls.EndpointAngleJet.SlowSecondReduction
public import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.ScaleStationarity
public import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.FirstLegScaleExpansion
public import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.MixedFlatPath
public import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.QuotientGerm
import all ReasLib.Optimization.DFP.TwoPhaseControls.EndpointAngleJet.SlowSecondReduction

/-!
# Intermediate slow-slope germ on the polynomial slow graph

This companion combines the pure-scale first-leg expansion with the flat transverse
slice and proves the corrected seventh-order intermediate-slope remainder.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.EndpointAngleJet

private theorem firstLeg_gradientFactor_scale_hasDerivAt_fst (p h : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (DFP.FirstLeg.gradientFactors ε p h).1) 0 0 := by
  have hgradient : HasDerivAt
      (fun ε : ℝ ↦ DFP.FirstLeg.gradientFactors ε p h) (0, 0) 0 := by
    simpa using
      (DFP.TwoLeg.firstLegFactors_scale_hasDerivAt p h).hasFDerivAt.snd.hasDerivAt
  simpa using hgradient.hasFDerivAt.fst.hasDerivAt

private theorem firstLeg_gradientFactor_scale_hasDerivAt_snd (p h : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (DFP.FirstLeg.gradientFactors ε p h).2) 0 0 := by
  have hgradient : HasDerivAt
      (fun ε : ℝ ↦ DFP.FirstLeg.gradientFactors ε p h) (0, 0) 0 := by
    simpa using
      (DFP.TwoLeg.firstLegFactors_scale_hasDerivAt p h).hasFDerivAt.snd.hasDerivAt
  simpa using hgradient.hasFDerivAt.snd.hasDerivAt

private theorem gradientFactor_fst_scale_transverse_cross_eq_zero
    (v : ℝ × ℝ × ℝ) (hv : v.1 = 0) :
    iteratedFDeriv ℝ 2
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1)
        (0, 2, 1) ![((1, 0, 0) : ℝ × ℝ × ℝ), v] = 0 := by
  have hf : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
    exact analyticAt_fst.comp
      ((analyticAt_fst.comp analyticAt_snd).comp DFP.FirstLeg.factorsAnalytic)
  refine DFP.TwoLeg.iteratedFDeriv_scale_transverse_eq_zero_of_scaleStationarity _ hf ?_ v hv
  intro p h _ _
  exact firstLeg_gradientFactor_scale_hasDerivAt_fst p h

private theorem gradientFactor_snd_scale_transverse_cross_eq_zero
    (v : ℝ × ℝ × ℝ) (hv : v.1 = 0) :
    iteratedFDeriv ℝ 2
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2)
        (0, 2, 1) ![((1, 0, 0) : ℝ × ℝ × ℝ), v] = 0 := by
  have hf : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2) (0, 2, 1) := by
    exact analyticAt_snd.comp
      ((analyticAt_fst.comp analyticAt_snd).comp DFP.FirstLeg.factorsAnalytic)
  refine DFP.TwoLeg.iteratedFDeriv_scale_transverse_eq_zero_of_scaleStationarity _ hf ?_ v hv
  intro p h _ _
  exact firstLeg_gradientFactor_scale_hasDerivAt_snd p h

end DFP.TwoLeg.EndpointAngleJet
namespace DFP.TwoLeg.EndpointAngleJet

/-- Along the polynomial slow graph, each first-leg gradient factor differs
from its displayed degree-four polynomial by a remainder of order five at zero. -/
theorem slowFirstLegGradientFactors_eqModPow_five :
    DFP.TwoLeg.EqModPow 5
        (fun ε : ℝ ↦
          (DFP.FirstLeg.gradientFactors
            (DFP.TwoLeg.slowGraphJetPath ε).1
            (DFP.TwoLeg.slowGraphJetPath ε).2.1
            (DFP.TwoLeg.slowGraphJetPath ε).2.2).1)
        (fun ε : ℝ ↦ 1 - 2 * ε ^ 3 - (5 / 2) * ε ^ 4) ∧
      DFP.TwoLeg.EqModPow 5
        (fun ε : ℝ ↦
          (DFP.FirstLeg.gradientFactors
            (DFP.TwoLeg.slowGraphJetPath ε).1
            (DFP.TwoLeg.slowGraphJetPath ε).2.1
            (DFP.TwoLeg.slowGraphJetPath ε).2.2).2)
        (fun ε : ℝ ↦ 1 + (56 / 5) * ε ^ 3 - (11 / 10) * ε ^ 4) := by
  let Q : (ℝ × ℝ × ℝ) → ℝ := fun x ↦
    (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1
  let U : (ℝ × ℝ × ℝ) → ℝ := fun x ↦
    (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2
  let a : ℝ × ℝ × ℝ := (0, 2, 1)
  let u : ℝ × ℝ × ℝ := (1, 0, 0)
  let v₃ : ℝ × ℝ × ℝ := (0, 198 / 5, 8)
  let v₄ : ℝ × ℝ × ℝ := (0, -9 / 5, 0)
  let full : ℝ → ℝ × ℝ × ℝ := fun ε ↦
    (ε, 2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4,
      1 + 8 * ε ^ 3)
  let pure : ℝ → ℝ × ℝ × ℝ := fun ε ↦ (ε, 2, 1)
  let flat : ℝ → ℝ × ℝ × ℝ := fun ε ↦
    (0, 2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4,
      1 + 8 * ε ^ 3)
  let QP : ℝ → ℝ := fun ε ↦ 1 - 2 * ε ^ 3 - (5 / 2) * ε ^ 4
  let UP : ℝ → ℝ := fun ε ↦ 1 - 2 * ε ^ 3 - (1 / 2) * ε ^ 4
  let QflatP : ℝ → ℝ := fun _ ↦ 1
  let UflatP : ℝ → ℝ := fun ε ↦
    1 + (66 / 5) * ε ^ 3 - (3 / 5) * ε ^ 4
  have hgradient : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2) a := by
    have hgradientBase : AnalyticAt ℝ
        (fun x : ℝ × ℝ × ℝ ↦
          DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2) (0, 2, 1) := by
      apply ((analyticAt_fst.comp analyticAt_snd).comp
        DFP.FirstLeg.factorsAnalytic).congr
      filter_upwards [] with x
      rfl
    simpa only [a] using hgradientBase
  have hQanalytic : AnalyticAt ℝ Q a := analyticAt_fst.comp hgradient
  have hUanalytic : AnalyticAt ℝ U a := analyticAt_snd.comp hgradient
  have hQmixedRaw := FiniteTaylorJet.analytic_mixed_cubic_quartic_isBigO
    Q a u v₃ v₄ hQanalytic
      (gradientFactor_fst_scale_transverse_cross_eq_zero v₃ (by rfl))
  have hUmixedRaw := FiniteTaylorJet.analytic_mixed_cubic_quartic_isBigO
    U a u v₃ v₄ hUanalytic
      (gradientFactor_snd_scale_transverse_cross_eq_zero v₃ (by rfl))
  have hQmixed : DFP.TwoLeg.EqModPow 5 (fun ε ↦ Q (full ε))
      (fun ε ↦ Q (pure ε) + Q (flat ε) - 1) := by
    apply DFP.TwoLeg.EqModPow.of_isBigO
    refine hQmixedRaw.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact Filter.Eventually.of_forall (fun ε ↦ by
      dsimp [a, u, v₃, v₄, full, pure, flat, Q]
      ring_nf
      rw [DFP.TwoLeg.firstLeg_gradientFactors_zero, DFP.TwoLeg.firstLeg_gradientFactors_zero]
      ring)
  have hUmixed : DFP.TwoLeg.EqModPow 5 (fun ε ↦ U (full ε))
      (fun ε ↦ U (pure ε) + U (flat ε) - 1) := by
    apply DFP.TwoLeg.EqModPow.of_isBigO
    refine hUmixedRaw.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact Filter.Eventually.of_forall (fun ε ↦ by
      dsimp [a, u, v₃, v₄, full, pure, flat, U]
      ring_nf
      rw [DFP.TwoLeg.firstLeg_gradientFactors_zero, DFP.TwoLeg.firstLeg_gradientFactors_zero]
      ring)
  have hQpure : DFP.TwoLeg.EqModPow 5 (fun ε ↦ Q (pure ε)) QP := by
    simpa only [Q, pure, QP] using
      DFP.TwoLeg.firstLeg_scale_factor_expansions.2.2.1
  have hUpure : DFP.TwoLeg.EqModPow 5 (fun ε ↦ U (pure ε)) UP := by
    simpa only [U, pure, UP] using
      DFP.TwoLeg.firstLeg_scale_factor_expansions.2.2.2
  have hQflat : DFP.TwoLeg.EqModPow 5 (fun ε ↦ Q (flat ε)) QflatP := by
    apply DFP.TwoLeg.EqModPow.of_eq 5
    intro ε
    dsimp only [Q, flat, QflatP]
    rw [DFP.TwoLeg.firstLeg_gradientFactors_zero]
  have hUflat : DFP.TwoLeg.EqModPow 5 (fun ε ↦ U (flat ε)) UflatP := by
    apply DFP.TwoLeg.EqModPow.of_eq 5
    intro ε
    dsimp only [U, flat, UflatP]
    rw [DFP.TwoLeg.firstLeg_gradientFactors_zero]
    dsimp
    ring
  have hQassembled := (hQpure.add hQflat).sub
    (DFP.TwoLeg.EqModPow.refl 5 (fun _ : ℝ ↦ (1 : ℝ)))
  have hUassembled := (hUpure.add hUflat).sub
    (DFP.TwoLeg.EqModPow.refl 5 (fun _ : ℝ ↦ (1 : ℝ)))
  constructor
  · have h := hQmixed.trans hQassembled
    exact DFP.TwoLeg.EqModPow.congr h
      (fun ε ↦ by simp only [full, Q, DFP.TwoLeg.slowGraphJetPath_apply])
      (fun ε ↦ by dsimp only [QP, QflatP]; ring)
  · have h := hUmixed.trans hUassembled
    exact DFP.TwoLeg.EqModPow.congr h
      (fun ε ↦ by simp only [full, U, DFP.TwoLeg.slowGraphJetPath_apply])
      (fun ε ↦ by dsimp only [UP, UflatP]; ring)

end DFP.TwoLeg.EndpointAngleJet
namespace DFP.TwoLeg.EndpointAngleJet

/-- The corrected sixth-order polynomial captures the intermediate slow-graph
slope with a seventh-order remainder. -/
theorem slowIntermediateSlope_remainder :
    (fun ε : ℝ ↦ slowIntermediateSlope ε -
      slowIntermediateSlopePolynomial ε) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 7) := by
  let Q : ℝ → ℝ := fun ε ↦
    (DFP.FirstLeg.gradientFactors
      (DFP.TwoLeg.slowGraphJetPath ε).1
      (DFP.TwoLeg.slowGraphJetPath ε).2.1
      (DFP.TwoLeg.slowGraphJetPath ε).2.2).1
  let U : ℝ → ℝ := fun ε ↦
    (DFP.FirstLeg.gradientFactors
      (DFP.TwoLeg.slowGraphJetPath ε).1
      (DFP.TwoLeg.slowGraphJetPath ε).2.1
      (DFP.TwoLeg.slowGraphJetPath ε).2.2).2
  let QP : ℝ → ℝ := fun ε ↦ 1 - 2 * ε ^ 3 - (5 / 2) * ε ^ 4
  let UP : ℝ → ℝ := fun ε ↦
    1 + (56 / 5) * ε ^ 3 - (11 / 10) * ε ^ 4
  let R : ℝ → ℝ := fun ε ↦ 1 + (66 / 5) * ε ^ 3 + (7 / 5) * ε ^ 4
  rcases slowFirstLegGradientFactors_eqModPow_five with ⟨hQraw, hUraw⟩
  have hQ : DFP.TwoLeg.EqModPow 5 Q QP := by
    simpa only [Q, QP] using hQraw
  have hU : DFP.TwoLeg.EqModPow 5 U UP := by
    simpa only [U, UP] using hUraw
  have hpoly : DFP.TwoLeg.EqModPow 5 UP (fun ε ↦ QP ε * R ε) := by
    apply DFP.TwoLeg.EqModPow.of_factor
      (q := fun ε : ℝ ↦
        (132 / 5) * ε + (179 / 5) * ε ^ 2 + (7 / 2) * ε ^ 3)
    · fun_prop
    · intro ε
      dsimp only [UP, QP, R]
      ring
  have hQPcont : ContinuousAt QP 0 := by
    dsimp only [QP]
    fun_prop
  have hRcont : ContinuousAt R 0 := by
    dsimp only [R]
    fun_prop
  have hpath : ContinuousAt DFP.TwoLeg.slowGraphJetPath 0 := by
    unfold DFP.TwoLeg.slowGraphJetPath DFP.TwoLeg.graphJetPath
    fun_prop
  have hpathZero :
      DFP.TwoLeg.slowGraphJetPath 0 = ((0, 2, 1) : ℝ × ℝ × ℝ) := by
    norm_num [DFP.TwoLeg.slowGraphJetPath, DFP.TwoLeg.graphJetPath]
  have hgradient : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2) (0, 2, 1) := by
    apply ((analyticAt_fst.comp analyticAt_snd).comp
      DFP.FirstLeg.factorsAnalytic).congr
    filter_upwards [] with x
    rfl
  have hQouter : ContinuousAt
      (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1)
      (DFP.TwoLeg.slowGraphJetPath 0) := by
    rw [hpathZero]
    exact (analyticAt_fst.comp hgradient).continuousAt
  have hQcont : ContinuousAt Q 0 := by
    exact hQouter.comp hpath
  have hQzero : Q 0 ≠ 0 := by
    dsimp only [Q]
    rw [hpathZero, DFP.TwoLeg.firstLeg_gradientFactors_zero]
    norm_num
  have hRatio : DFP.TwoLeg.EqModPow 5 (fun ε ↦ U ε / Q ε) R :=
    DFP.TwoLeg.EqModPow.div_approx hU hQ hpoly hQPcont hRcont hQcont hQzero
  have hScaled := hRatio.mul_pow_left (k := 2)
  have hSlope : DFP.TwoLeg.EqModPow 7 slowIntermediateSlope
      slowIntermediateSlopePolynomial := by
    apply DFP.TwoLeg.EqModPow.congr hScaled
    · intro ε
      dsimp only [slowIntermediateSlope, Q, U]
      ring
    · intro ε
      dsimp only [slowIntermediateSlopePolynomial, R]
      ring
  exact hSlope.to_isBigO

end DFP.TwoLeg.EndpointAngleJet
