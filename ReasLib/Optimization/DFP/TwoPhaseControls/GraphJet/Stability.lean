/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.GraphJet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Stability along the polynomial slow graph

Fifth-order control of both coordinates gives convergence to the base point
and transfers the same error bound to a continuously differentiable observable.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Internal

/-- Both parameters converge to the slow graph base values. -/
protected theorem slowGraphParameters_tendsto (p h : ℝ → ℝ)
    (hp : (fun ε : ℝ ↦
      p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (hh : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5)) :
    Tendsto p (𝓝 0) (𝓝 2) ∧ Tendsto h (𝓝 0) (𝓝 1) := by
  let p₀ : ℝ → ℝ := fun ε ↦
    2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4
  let h₀ : ℝ → ℝ := fun ε ↦ 1 + 8 * ε ^ 3
  have hpowFive : Tendsto (fun ε : ℝ ↦ ε ^ 5) (𝓝 0) (𝓝 0) := by
    have hcontinuous : ContinuousAt (fun ε : ℝ ↦ ε ^ 5) 0 := by
      fun_prop
    convert hcontinuous.tendsto using 1
    norm_num
  have hp₀Tendsto : Tendsto p₀ (𝓝 0) (𝓝 2) := by
    have hcontinuous : ContinuousAt p₀ 0 := by
      dsimp only [p₀]
      fun_prop
    convert hcontinuous.tendsto using 1
    norm_num [p₀]
  have hh₀Tendsto : Tendsto h₀ (𝓝 0) (𝓝 1) := by
    have hcontinuous : ContinuousAt h₀ 0 := by
      dsimp only [h₀]
      fun_prop
    convert hcontinuous.tendsto using 1
    norm_num [h₀]
  have hpDiff : (fun ε ↦ p ε - p₀ ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    simpa only [p₀] using hp
  have hhDiff : (fun ε ↦ h ε - h₀ ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    simpa only [h₀] using hh
  constructor
  · simpa only [sub_add_cancel, zero_add] using
      (hpDiff.trans_tendsto hpowFive).add hp₀Tendsto
  · simpa only [sub_add_cancel, zero_add] using
      (hhDiff.trans_tendsto hpowFive).add hh₀Tendsto

/-- A C¹ observable preserves fifth-order closeness to the slow graph. -/
protected theorem smoothFactorStabilityUnderGraphJets
    (G : ℝ × ℝ × ℝ → ℝ)
    (hG : ContDiffAt ℝ 1 G ((0, 2, 1) : ℝ × ℝ × ℝ))
    (p h : ℝ → ℝ)
    (hp : (fun ε : ℝ ↦
      p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (hh : (fun ε : ℝ ↦
      h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5)) :
    (fun ε : ℝ ↦ G (ε, p ε, h ε) - G (slowGraphJetPath ε)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5) := by
  let p0 : ℝ → ℝ :=
    fun ε ↦ 2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4
  let h0 : ℝ → ℝ := fun ε ↦ 1 + 8 * ε ^ 3
  let x : ℝ → ℝ × ℝ × ℝ := fun ε ↦ (ε, p ε, h ε)
  let x0 : ℝ → ℝ × ℝ × ℝ := fun ε ↦ (ε, p0 ε, h0 ε)
  have hpDiff :
      (fun ε ↦ p ε - p0 ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    simpa only [p0] using hp
  have hhDiff :
      (fun ε ↦ h ε - h0 ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    simpa only [h0] using hh
  obtain ⟨hpTendsto, hhTendsto⟩ := Internal.slowGraphParameters_tendsto p h hp hh
  have hxTendsto :
      Tendsto x (𝓝 0) (𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ)) := by
    simpa only [x, id_eq, nhds_prod_eq] using
      tendsto_id.prodMk (hpTendsto.prodMk hhTendsto)
  have hx0Tendsto :
      Tendsto x0 (𝓝 0) (𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ)) := by
    have hc : ContinuousAt x0 0 := by
      dsimp only [x0, p0, h0]
      fun_prop
    convert hc.tendsto using 1
    norm_num [x0, p0, h0]
  have hpathDiff :
      (fun ε ↦ x ε - x0 ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5) :=
      Asymptotics.isBigO_zero _ _
    simpa [x, x0] using hzero.prod_left (hpDiff.prod_left hhDiff)
  have houter := hG.hasStrictFDerivAt one_ne_zero |>.isBigO_sub
  have hpairs :
      Tendsto (fun ε ↦ (x ε, x0 ε)) (𝓝 0)
        (𝓝 (((0, 2, 1), (0, 2, 1)) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) := by
    simpa only [nhds_prod_eq] using hxTendsto.prodMk hx0Tendsto
  have hcomposed := houter.comp_tendsto hpairs
  have hcomposed' :
      (fun ε ↦ G (x ε) - G (x0 ε)) =O[𝓝 0]
        (fun ε ↦ x ε - x0 ε) := by
    simpa only [Function.comp_def] using hcomposed
  have hstability := hcomposed'.trans hpathDiff
  simpa only [x, x0, p0, h0, slowGraphJetPath_apply] using hstability

end DFP.TwoLeg.Internal
