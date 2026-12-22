/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph
public import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.Taylor
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.PeanoComparison
public import ReasLib.Optimization.DFP.StableMatrix
import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.CoefficientEquations
public import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.Flatness
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap.CenterJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap.Linearization
public import ReasLib.Optimization.DFP.TwoPhaseControls.TransverseJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import all ReasLib.Optimization.DFP.TwoPhaseControls.StateMap

/-!
# Local invariant slow curve for the two-leg DFP map

The state map is put in center and stable coordinates about the fixed point
`(0, 2, 1)`. Its linearization is the identity on the scale coordinate and
contracts the two transverse coordinates in a weighted norm. The local invariant
graph theorem gives a `C⁷` forward-invariant graph tangent to the signed-scale axis.

Solving the coefficient equations from invariance gives the transverse polynomials
`2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4` and `1 + 8 * ε ^ 3`,
each with an `O(ε ^ 5)` remainder. On this graph the next scale is
`ε - (3 / 2) * ε ^ 4 + (5 / 4) * ε ^ 5 + O(ε ^ 6)`.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg

noncomputable section

/-- The linear coordinate change
identifying the two transverse state coordinates with `Fin 2 → ℝ`. -/
private noncomputable def slowCurveStateEquiv :
    (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The fixed state about which
the center-stable dynamics is translated. -/
private def slowCurveBase : ℝ × ℝ × ℝ :=
  (0, 2, 1)

/-- The state map translated to
the origin and expressed in stable `Fin 2` coordinates. -/
private noncomputable def slowCurveShiftedMap
    (x : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) :=
  slowCurveStateEquiv.symm
    (stateMap (slowCurveStateEquiv x + slowCurveBase) - slowCurveBase)

/-- Evaluation of the state
coordinate change on a center-stable vector. -/
private theorem slowCurveStateEquiv_apply (x : ℝ × (Fin 2 → ℝ)) :
    slowCurveStateEquiv x = (x.1, x.2 0, x.2 1) := by
  rfl

/-- Evaluation of the inverse
state coordinate change. -/
private theorem slowCurveStateEquiv_symm_apply (x : ℝ × ℝ × ℝ) :
    slowCurveStateEquiv.symm x = (x.1, ![x.2.1, x.2.2]) := by
  rfl

/-- Coordinate formula for the
translated state map. -/
private theorem slowCurveShiftedMap_apply (ε : ℝ) (z : Fin 2 → ℝ) :
    slowCurveShiftedMap (ε, z) =
      let y := stateMap (ε, z 0 + 2, z 1 + 1)
      (y.1, ![y.2.1 - 2, y.2.2 - 1]) := by
  rw [slowCurveShiftedMap, slowCurveStateEquiv_apply]
  simp only [slowCurveBase, Prod.mk_add_mk, add_zero]
  rw [slowCurveStateEquiv_symm_apply]
  apply Prod.ext
  · simp
  · funext i
    fin_cases i
    · simp
    · simp

/-- The translated state map fixes
the origin in center-stable coordinates. -/
private theorem slowCurveShiftedMap_zero :
    slowCurveShiftedMap (0, 0) = (0, 0) := by
  have hinput : slowCurveStateEquiv (0, 0) + slowCurveBase = (0, 2, 1) := by
    rw [slowCurveStateEquiv_apply]
    norm_num [slowCurveBase]
  rw [slowCurveShiftedMap, hinput, stateMap_base]
  rw [slowCurveBase, sub_self, slowCurveStateEquiv_symm_apply]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i
    · rfl
    · rfl

/-- The translated state map is
`C^7` at the center-stable origin. -/
private theorem slowCurveShiftedMap_contDiffAt :
    ContDiffAt ℝ 7 slowCurveShiftedMap (0, 0) := by
  have hinput : ContDiffAt ℝ 7
      (fun x : ℝ × (Fin 2 → ℝ) ↦ slowCurveStateEquiv x + slowCurveBase) (0, 0) := by
    exact slowCurveStateEquiv.contDiff.contDiffAt.add contDiffAt_const
  have hinputBase : slowCurveStateEquiv (0, 0) + slowCurveBase = (0, 2, 1) := by
    rw [slowCurveStateEquiv_apply]
    norm_num [slowCurveBase]
  have hstate : ContDiffAt ℝ 7
      (fun x : ℝ × (Fin 2 → ℝ) ↦
        stateMap (slowCurveStateEquiv x + slowCurveBase)) (0, 0) := by
    have houter : ContDiffAt ℝ 7 stateMap
        (slowCurveStateEquiv (0, 0) + slowCurveBase) := by
      simpa only [hinputBase] using stateMapAnalytic.contDiffAt
    exact houter.comp (0, 0) hinput
  have hbase : ContDiffAt ℝ 7
      (fun _ : ℝ × (Fin 2 → ℝ) ↦ slowCurveBase) (0, 0) :=
    contDiffAt_const
  have htranslated := hstate.sub hbase
  have houtput := htranslated.continuousLinearMap_comp
    slowCurveStateEquiv.symm.toContinuousLinearMap
  apply houtput.congr_of_eventuallyEq
  filter_upwards [] with x
  rfl

/-- The derivative of the translated
state map is the center identity together with `DFPStable.map`. -/
private theorem slowCurveShiftedMap_hasFDerivAt :
    HasFDerivAt slowCurveShiftedMap
      (LocalCutoff.centerStable
        (Module.End.toContinuousLinearMap (Fin 2 → ℝ) DFPStable.map)) (0, 0) := by
  have hinput : HasFDerivAt
      (fun x : ℝ × (Fin 2 → ℝ) ↦ slowCurveStateEquiv x + slowCurveBase)
      slowCurveStateEquiv.toContinuousLinearMap (0, 0) :=
    slowCurveStateEquiv.toContinuousLinearMap.hasFDerivAt.add_const slowCurveBase
  have hinputBase : slowCurveStateEquiv (0, 0) + slowCurveBase = (0, 2, 1) := by
    rw [slowCurveStateEquiv_apply]
    norm_num [slowCurveBase]
  have hstateAtBase : HasFDerivAt stateMap
      (fderiv ℝ stateMap (0, 2, 1)) (0, 2, 1) :=
    stateMapAnalytic.differentiableAt.hasFDerivAt
  have hstateAtInput : HasFDerivAt stateMap
      (fderiv ℝ stateMap (0, 2, 1))
      (slowCurveStateEquiv (0, 0) + slowCurveBase) := by
    simpa only [hinputBase] using hstateAtBase
  have hinner := hstateAtInput.comp (0, 0) hinput
  have htranslated := hinner.sub_const slowCurveBase
  have hconjugated := slowCurveStateEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp
    (0, 0) htranslated
  have hraw : HasFDerivAt slowCurveShiftedMap
      (slowCurveStateEquiv.symm.toContinuousLinearMap.comp
        ((fderiv ℝ stateMap (0, 2, 1)).comp
          slowCurveStateEquiv.toContinuousLinearMap)) (0, 0) := by
    apply hconjugated.congr_of_eventuallyEq
    filter_upwards [] with x
    rfl
  apply hraw.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change slowCurveStateEquiv.symm
      (fderiv ℝ stateMap (0, 2, 1) (slowCurveStateEquiv v)) = _
  rw [
    slowCurveStateEquiv_apply, stateMap_fderiv_apply,
    slowCurveStateEquiv_symm_apply, LocalCutoff.centerStable_apply]
  change _ = (v.1, DFPStable.map v.2)
  rw [DFPStable.map_apply, DFPStable.matrix_mulVec]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i
    · dsimp
      ring
    · rfl

/-- The stable matrix contracts the
weighted coordinate seminorm at rate `1 / 2`. -/
private theorem slowCurveStableMap_isContractingHalf :
    DFPStable.weightedSum.IsContracting DFPStable.map (1 / 2) := by
  rw [Seminorm.isContracting_iff]
  refine ⟨1 / 3, ?_, ?_⟩
  · norm_num
  · exact DFPStable.weightedSum_contracts.1

/-- The translated center-stable
dynamics admits a local `C^7` invariant graph in `Fin 2` coordinates. -/
private theorem exists_shiftedSlowCurveGraph :
    ∃ ζ : ℝ → (Fin 2 → ℝ),
      ContDiffAt ℝ 7 ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] (Fin 2 → ℝ)) 0 ∧
            (fun u ↦ (slowCurveShiftedMap (u, ζ u)).2) =ᶠ[𝓝 0]
              (fun u ↦ ζ (slowCurveShiftedMap (u, ζ u)).1) := by
  have hsmoothnessOrder : 2 ≤ 7 := by
    norm_num
  have hrate : (1 / 2 : NNReal) < 1 := by
    norm_num
  exact LocalInvariantGraph.existsOfEquivalentContractingSeminorm 7
    slowCurveShiftedMap DFPStable.map DFPStable.weightedSum (1 / 2)
    hsmoothnessOrder slowCurveShiftedMap_contDiffAt slowCurveShiftedMap_zero
    slowCurveShiftedMap_hasFDerivAt DFPStable.weightedSum_isEquivalent
    slowCurveStableMap_isContractingHalf hrate

/-- Translate a shifted invariant graph back to the original state coordinates. -/
private theorem slowCurve_of_shiftedGraph
    (ζ : ℝ → (Fin 2 → ℝ)) (hζ_smooth : ContDiffAt ℝ 7 ζ 0)
    (hζ_zero : ζ 0 = 0) (hζ_deriv : HasFDerivAt ζ (0 : ℝ →L[ℝ] (Fin 2 → ℝ)) 0)
    (hζ_invariant : (fun u ↦ (slowCurveShiftedMap (u, ζ u)).2) =ᶠ[𝓝 0]
      (fun u ↦ ζ (slowCurveShiftedMap (u, ζ u)).1)) :
    let p : ℝ → ℝ := fun ε ↦ ζ ε 0 + 2
    let h : ℝ → ℝ := fun ε ↦ ζ ε 1 + 1
    ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0 ∧
      (p 0, h 0) = (2, 1) ∧
        HasFDerivAt (fun ε ↦ (p ε, h ε))
          (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0 ∧
          (fun ε ↦ stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
            (fun ε ↦
              let ε' := (stateMap (ε, p ε, h ε)).1
              (ε', p ε', h ε')) := by
  intro p h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpair := hζ_smooth.continuousLinearMap_comp
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap
    have hconstant : ContDiffAt ℝ 7
        (fun _ : ℝ ↦ ((2, 1) : ℝ × ℝ)) 0 :=
      contDiffAt_const
    have htranslated := hpair.add hconstant
    apply htranslated.congr_of_eventuallyEq
    filter_upwards [] with ε
    rfl
  · simp only [p, h, hζ_zero, Pi.zero_apply, zero_add]
  · have hpair :=
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp
        0 hζ_deriv
    have htranslated := hpair.add_const ((2, 1) : ℝ × ℝ)
    have hzero :
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.comp
            (0 : ℝ →L[ℝ] (Fin 2 → ℝ)) =
          (0 : ℝ →L[ℝ] (ℝ × ℝ)) := by
      apply ContinuousLinearMap.ext
      intro x
      simp
    have htranslatedZero := htranslated.congr_fderiv hzero
    apply htranslatedZero.congr_of_eventuallyEq
    filter_upwards [] with ε
    rfl
  · filter_upwards [hζ_invariant] with ε hε
    rw [slowCurveShiftedMap_apply] at hε
    dsimp only [p, h]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · have hshape := congrArg (fun z : Fin 2 → ℝ ↦ z 0) hε
        simp only [Matrix.cons_val_zero] at hshape
        linarith
      · have hhigh := congrArg (fun z : Fin 2 → ℝ ↦ z 1) hε
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hhigh
        linarith

/-- The canonical two-leg state map admits a locally forward-invariant `C^7` graph
through `(0, 2, 1)`, tangent to the signed-scale axis, with the stated transverse
jets and signed-scale recurrence. -/
theorem exists_localForwardInvariantSlowCurve :
    ∃ p h : ℝ → ℝ,
      ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0 ∧
        (p 0, h 0) = (2, 1) ∧
          HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0 ∧
            (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
              (fun ε ↦
                let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
                (ε', p ε', h ε')) ∧
              (fun ε : ℝ ↦
                p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
                (fun ε : ℝ ↦ ε ^ 5) ∧
                (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
                  (fun ε : ℝ ↦ ε ^ 5) ∧
                  (fun ε : ℝ ↦
                    (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1 -
                      (ε - (3 / 2) * ε ^ 4 + (5 / 4) * ε ^ 5)) =O[𝓝 0]
                    (fun ε : ℝ ↦ ε ^ 6) := by
  obtain ⟨ζ, hζ_smooth, hζ_zero, hζ_deriv, hζ_invariant⟩ :=
    exists_shiftedSlowCurveGraph
  let p : ℝ → ℝ := fun ε ↦ ζ ε 0 + 2
  let h : ℝ → ℝ := fun ε ↦ ζ ε 1 + 1
  obtain ⟨hcont, hbase, htangent, hinvariant⟩ :=
    slowCurve_of_shiftedGraph ζ hζ_smooth hζ_zero hζ_deriv hζ_invariant
  have htwoSeven : (2 : WithTop ℕ∞) ≤ 7 := by
    norm_num
  have hfiveSeven : (5 : WithTop ℕ∞) ≤ 7 := by
    norm_num
  have hcontTwo : ContDiffAt ℝ 2 (fun ε ↦ (p ε, h ε)) 0 :=
    hcont.of_le htwoSeven
  have hcontFive : ContDiffAt ℝ 5 (fun ε ↦ (p ε, h ε)) 0 :=
    hcont.of_le hfiveSeven
  obtain ⟨hpFirst, hhFirst, hpSecond, hhSecond⟩ :=
    slowCurveInvariantGraph_secondOrderFlat p h hcontTwo hbase htangent hinvariant
  obtain ⟨P₃, H₃, P₄, H₄, hpJet, hhJet⟩ :=
    exists_slowGraphTaylorCoefficients p h hcontFive hbase
      hpFirst hhFirst hpSecond hhSecond
  obtain ⟨hshapeCubic, hhighCubic, hshapeQuartic, hhighQuartic⟩ :=
    slowGraphCoefficientEquations
      p h P₃ H₃ P₄ H₄ hinvariant hpJet hhJet
  have hH₃ : H₃ = 8 := by
    linarith
  have hP₃ : P₃ = 198 / 5 := by
    linarith
  have hH₄ : H₄ = 0 := by
    linarith
  have hP₄ : P₄ = -9 / 5 := by
    linarith
  have hpTarget :
      (fun ε : ℝ ↦
        p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5) := by
    refine hpJet.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [] with ε
    rw [hP₃, hP₄]
    ring
  have hhTarget :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5) := by
    refine hhJet.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [] with ε
    rw [hH₃, hH₄]
    ring
  have hrecurrence := slowGraphSignedRecurrence p h hpTarget hhTarget
  have hstateRecurrence :
      (fun ε : ℝ ↦
        (stateMap (ε, p ε, h ε)).1 -
          (ε - (3 / 2) * ε ^ 4 + (5 / 4) * ε ^ 5)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 6) := by
    simpa only [stateMap, signedEpsilon] using hrecurrence
  exact ⟨p, h, hcont, hbase, htangent, hinvariant,
    hpTarget, hhTarget, hstateRecurrence⟩

end

end DFP.TwoLeg
