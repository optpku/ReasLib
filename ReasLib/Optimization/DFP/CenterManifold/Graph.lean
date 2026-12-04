/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.CenterManifold.RegularStep

public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap.Linearization
public import ReasLib.Optimization.DFP.TwoPhaseOrbit
public import ReasLib.Optimization.DFP.AbstractSecantStep.Wolfe
public import ReasLib.Analysis.Calculus.LocalCutoff.CenterStable
public import ReasLib.Analysis.Calculus.LocalInvariantGraph
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.GraphIterateBounds
public import ReasLib.Optimization.DFP.TwoPhaseControls.AmplitudeJet
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterDisplacement
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterTailUniform
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterConvergence
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.AmplitudeTail
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.FrameAngleDivergence
public import ReasLib.Topology.Real.VanishingStepModulo
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import ReasLib.LinearAlgebra.Matrix.OrthogonalTransport
public import ReasLib.Topology.Sequences.Interleave
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepLength
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointGradientLimit
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.PhaseRadiusApproximation
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
import all ReasLib.Geometry.Euclidean.Plane.Rotation
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.SpectralRecovery
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.Taylor
import all ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve
import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.CoefficientEquations
import all ReasLib.Analysis.Calculus.LocalInvariantGraph

/-!
# The separate spectral recurrence of Section 6

The regular one-step formulas below are the exact inverse DFP update in the
current eigenbasis. The two controls keep the same cycle scale while the
intermediate eigenbasis changes. The signed two-step map and its linearization
are those of `cm-two-step-map`, independently of the polar construction.

The source C⁷ graph is constructed from uniform C⁸ zero-start graph-transform
iterates and Arzelà–Ascoli. `centerProposition` includes the literal initialization,
infinite actual recurrence and inverse-cubic scale law for every sufficiently
small positive initial scale. The Section 6.3 interfaces retain the same physical
orbit, source frame first crossings, cancellation constants and limiting circle.
No polar or earlier counterexample existence theorem is used here.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics EuclideanSpace Matrix Topology


namespace ReasLib.Optimization.DFP.CenterManifold



theorem twoStepAnalytic :
    AnalyticAt ℝ DFP.TwoLeg.stateMap ((0, 2, 1) : ℝ × ℝ × ℝ) ∧
      DFP.TwoLeg.stateMap (0, 2, 1) = (0, 2, 1) := by
  exact ⟨DFP.TwoLeg.stateMapAnalytic, DFP.TwoLeg.stateMap_base⟩

/-- the zero-scale source cycle has exactly
the displayed rational radius, shape, and high eigenvalue factors. -/

theorem twoStepZeroSlice (p h : ℝ) (hp : 0 < p) (hh : 0 < h) :
    DFP.TwoLeg.radiusFactor 0 p h =
        9 * h * p * (p + 1) / (2 * (9 * h * p + (p + 1) ^ 2)) ∧
      (DFP.TwoLeg.stateMap (0, p, h)).2 =
        (4 * (9 * h * p + (p + 1) ^ 2) ^ 2 / (81 * h * p * (p + 1) ^ 2), 1) := by
  exact ⟨DFP.TwoLeg.radiusFactor_zero p h hp hh,
    DFP.TwoLeg.stateMap_zero_transverse p h hp hh⟩

/-- the linearization part. The derivative of the exact
source two-step map is `(δε,δp,δh) ↦ (δε,−δp/9+2δh/3,0)` and has the three
source eigenvalues `1`, `−1/9`, and `0`. Graph existence is a separate part. -/

theorem centerMapLinearization :
    (∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1) v =
        (v.1, (-(1 : ℝ) / 9) * v.2.1 + (2 / 3) * v.2.2, 0)) ∧
      Module.End.HasEigenvalue
        (fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1)).toLinearMap (1 : ℝ) ∧
      Module.End.HasEigenvalue
        (fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1)).toLinearMap (-(1 : ℝ) / 9) ∧
      Module.End.HasEigenvalue
        (fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1)).toLinearMap (0 : ℝ) := by
  exact ⟨DFP.TwoLeg.stateMap_fderiv_apply, DFP.TwoLeg.stateMap_centerEigenvalue,
    DFP.TwoLeg.stateMap_transverseEigenvalue_negNinth,
    DFP.TwoLeg.stateMap_transverseEigenvalue_zero⟩

/-- the literal initial point and gradient
are `(1,p(ε₀)*ε₀²)` and the literal initial matrix is `diag(h*p*ε₀⁴,h)`. -/

theorem graphTransformParameters (stableRate slope : ℝ)
    (hstable : stableRate < 1) (hslope : 0 < slope) :
    ∃ δ > 0,
      let m := 1 - δ * (1 + slope)
      let η := δ + (stableRate + δ) * slope
      0 < m ∧ η / m < slope ∧ stableRate + δ + η * δ / m < 1 ∧
        ∀ r : Fin 7, (stableRate + δ * (1 + slope)) / m ^ (r.val + 2) < 1 := by
  let m : ℝ → ℝ := fun δ ↦ 1 - δ * (1 + slope)
  let η : ℝ → ℝ := fun δ ↦ δ + (stableRate + δ) * slope
  have hm : ContinuousAt m 0 := by
    dsimp only [m]
    fun_prop
  have hη : ContinuousAt η 0 := by
    dsimp only [η]
    fun_prop
  have hmzero : m 0 ≠ 0 := by simp [m]
  have hmpos : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < m δ := by
    have hbase : 0 < m 0 := by simp [m]
    exact hm.eventually (Ioi_mem_nhds hbase)
  have hslopeBase : η 0 / m 0 < slope := by
    simp only [η, m, zero_mul, sub_zero, add_zero, zero_add, div_one]
    nlinarith
  have hslopeEvent : ∀ᶠ δ in 𝓝 (0 : ℝ), η δ / m δ < slope :=
    (hη.div hm hmzero).eventually (Iio_mem_nhds hslopeBase)
  have hcontractionContinuous :
      ContinuousAt (fun δ ↦ stableRate + δ + η δ * δ / m δ) 0 := by
    exact (continuousAt_const.add continuousAt_id).add
      ((hη.mul continuousAt_id).div hm hmzero)
  have hcontractionBase : stableRate + 0 + η 0 * 0 / m 0 < 1 := by
    simpa using hstable
  have hcontraction : ∀ᶠ δ in 𝓝 (0 : ℝ),
      stableRate + δ + η δ * δ / m δ < 1 :=
    hcontractionContinuous.eventually (Iio_mem_nhds hcontractionBase)
  have hhighest : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ r : Fin 7,
      (stableRate + δ * (1 + slope)) / m δ ^ (r.val + 2) < 1 := by
    apply Filter.eventually_all.mpr
    intro r
    have hcontinuous : ContinuousAt
        (fun δ ↦ (stableRate + δ * (1 + slope)) / m δ ^ (r.val + 2)) 0 := by
      have hnum : ContinuousAt (fun δ : ℝ ↦ stableRate + δ * (1 + slope)) 0 := by
        fun_prop
      exact hnum.div (hm.pow _) (pow_ne_zero _ hmzero)
    have hbase : (stableRate + 0 * (1 + slope)) / m 0 ^ (r.val + 2) < 1 := by
      simpa [m] using hstable
    exact hcontinuous.eventually (Iio_mem_nhds hbase)
  have hall := hmpos.and (hslopeEvent.and (hcontraction.and hhighest))
  obtain ⟨radius, hradius, hbound⟩ := Metric.eventually_nhds_iff.mp hall
  have hδ : 0 < radius / 2 := half_pos hradius
  have hdist : dist (radius / 2) 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact half_lt_self hradius
  exact ⟨radius / 2, hδ, hbound hdist⟩

/-- the stable linear block of the source
map, in the two transverse coordinates `(p−2,h−1)`. -/

def stableDerivative : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (((-(1 : ℝ) / 9) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((2 : ℝ) / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (0 : (ℝ × ℝ) →L[ℝ] ℝ)

/-- the stable block has the exact source
triangular action. -/

theorem stableDerivative_apply (z : ℝ × ℝ) :
    stableDerivative z = ((-(1 : ℝ) / 9) * z.1 + (2 / 3) * z.2, 0) := by
  simp [stableDerivative]

/-- the same source stable block strictly
contracts the product norm; the bound `7/9` is a coordinate-norm adapter. -/

theorem stableDerivative_norm_le : ‖stableDerivative‖ ≤ (7 / 9 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · norm_num
  · intro z
    rw [stableDerivative_apply]
    apply norm_prod_le_iff.mpr
    constructor
    · calc
        ‖(-(1 : ℝ) / 9) * z.1 + (2 / 3) * z.2‖ ≤
            ‖(-(1 : ℝ) / 9) * z.1‖ + ‖(2 / 3) * z.2‖ := norm_add_le _ _
        _ = (1 / 9 : ℝ) * ‖z.1‖ + (2 / 3) * ‖z.2‖ := by
          rw [norm_mul, norm_mul]
          norm_num
        _ ≤ (7 / 9 : ℝ) * ‖z‖ := by
          nlinarith [norm_fst_le z, norm_snd_le z]
    · simp only [norm_zero]
      positivity

/-- the source transverse derivative has
operator norm strictly below one. -/

theorem stableDerivative_norm_lt_one : ‖stableDerivative‖ < 1 := by
  have hrate : (7 / 9 : ℝ) < 1 := by norm_num
  exact stableDerivative_norm_le.trans_lt hrate

/-- translate the actual source map to the
center-stable origin, without changing its scale coordinate or parameter map. -/

def centeredStateMap (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  DFP.TwoLeg.stateMap (x + (0, 2, 1)) - (0, 2, 1)

/-- the centered map is the actual source
map expressed in `(ε,p−2,h−1)` coordinates. -/

theorem centeredStateMap_apply (ε u v : ℝ) :
    centeredStateMap (ε, u, v) =
      let y := DFP.TwoLeg.stateMap (ε, u + 2, v + 1)
      (y.1, y.2.1 - 2, y.2.2 - 1) := by
  simp only [centeredStateMap, Prod.mk_add_mk, add_zero]
  apply Prod.ext
  · simp
  · rfl

/-- the centered source map fixes zero. -/

theorem centeredStateMap_zero : centeredStateMap 0 = 0 := by
  simp [centeredStateMap, DFP.TwoLeg.stateMap_base]

/-- the centered source map is analytic
at zero, so all finite smoothness orders required by the graph transform are available. -/

theorem centeredStateMap_analyticAt : AnalyticAt ℝ centeredStateMap 0 := by
  have hinput : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦ x + (0, 2, 1)) 0 :=
    analyticAt_id.add analyticAt_const
  have houter : AnalyticAt ℝ DFP.TwoLeg.stateMap
      ((0 : ℝ × ℝ × ℝ) + (0, 2, 1)) := by
    simpa only [zero_add] using DFP.TwoLeg.stateMapAnalytic
  have hcomposition := houter.comp
    (f := fun x : ℝ × ℝ × ℝ ↦ x + (0, 2, 1)) (x := 0) hinput
  have hsub : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦ DFP.TwoLeg.stateMap (x + (0, 2, 1)) - (0, 2, 1)) 0 :=
    hcomposition.sub analyticAt_const
  exact hsub

/-- the derivative of the translated source
map is exactly its center identity plus the stable block. -/

theorem centeredStateMap_hasFDerivAt :
    HasFDerivAt centeredStateMap (LocalCutoff.centerStable stableDerivative) 0 := by
  have hinput : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x + (0, 2, 1))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) 0 :=
    (hasFDerivAt_id 0).add_const (0, 2, 1)
  have houter : HasFDerivAt DFP.TwoLeg.stateMap
      (fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1))
      ((0 : ℝ × ℝ × ℝ) + (0, 2, 1)) := by
    simpa only [zero_add] using DFP.TwoLeg.stateMapAnalytic.differentiableAt.hasFDerivAt
  have hraw := ((houter.comp 0 hinput).sub_const ((0, 2, 1) : ℝ × ℝ × ℝ))
  have hcentered : HasFDerivAt centeredStateMap
      ((fderiv ℝ DFP.TwoLeg.stateMap (0, 2, 1)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) 0 := by
    apply hraw.congr_of_eventuallyEq
    filter_upwards [] with x
    rfl
  apply hcentered.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rcases v with ⟨ε, u, v⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    DFP.TwoLeg.stateMap_fderiv_apply, LocalCutoff.centerStable_apply, stableDerivative_apply]

/-- an invariant C⁷ graph through the base,
tangent to the scale axis, has the actual source map's determined Taylor jets.
This is coefficient extraction from a supplied graph, not graph existence. -/

theorem invariantGraphTaylorJets (p h : ℝ → ℝ)
    (hsmooth : ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0)
    (hbase : (p 0, h 0) = (2, 1))
    (htangent : HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0)
    (hinvariant : (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
      (fun ε ↦
        let nextScale := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
        (nextScale, p nextScale, h nextScale))) :
    (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5) ∧
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) ∧
      (fun ε : ℝ ↦ (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1 -
        (ε - (3 / 2) * ε ^ 4 + (5 / 4) * ε ^ 5)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 6) := by
  have htwo : (2 : WithTop ℕ∞) ≤ 7 := by norm_num
  have hfive : (5 : WithTop ℕ∞) ≤ 7 := by norm_num
  obtain ⟨hpFirst, hhFirst, hpSecond, hhSecond⟩ :=
    DFP.TwoLeg.slowCurveInvariantGraph_secondOrderFlat p h (hsmooth.of_le htwo)
      hbase htangent hinvariant
  obtain ⟨P₃, H₃, P₄, H₄, hpJet, hhJet⟩ :=
    DFP.TwoLeg.exists_slowGraphTaylorCoefficients p h (hsmooth.of_le hfive)
      hbase hpFirst hhFirst hpSecond hhSecond
  obtain ⟨hshapeCubic, hhighCubic, hshapeQuartic, hhighQuartic⟩ :=
    DFP.TwoLeg.slowGraphCoefficientEquations p h P₃ H₃ P₄ H₄
      hinvariant hpJet hhJet
  have hH₃ : H₃ = 8 := by linarith
  have hP₃ : P₃ = 198 / 5 := by linarith
  have hH₄ : H₄ = 0 := by linarith
  have hP₄ : P₄ = -9 / 5 := by linarith
  have hpTarget :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5) := by
    apply hpJet.congr'
    · filter_upwards [] with ε
      rw [hP₃, hP₄]
      ring
    · rfl
  have hhTarget :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    simpa only [hH₃, hH₄, zero_mul, add_zero] using hhJet
  have hrecurrence := DFP.TwoLeg.slowGraphSignedRecurrence p h hpTarget hhTarget
  refine ⟨hpTarget, hhTarget, ?_⟩
  simpa only [DFP.TwoLeg.stateMap_fst] using hrecurrence

/-- coefficient extraction gives precisely
the three uniform cubic/quartic expansions displayed in cm-center-expansions.
The invariant graph itself must still be constructed by the source graph transform. -/

theorem invariantGraphSourceExpansions (p h : ℝ → ℝ)
    (hsmooth : ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0)
    (hbase : (p 0, h 0) = (2, 1))
    (htangent : HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0)
    (hinvariant : (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
      (fun ε ↦
        let nextScale := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
        (nextScale, p nextScale, h nextScale))) :
    (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1 -
        (ε - (3 / 2) * ε ^ 4)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
  obtain ⟨hpJet, hhJet, hscaleJet⟩ :=
    invariantGraphTaylorJets p h hsmooth hbase htangent hinvariant
  have hfourFive : 4 < 5 := by norm_num
  have hfiveSix : 5 < 6 := by norm_num
  have hpowerFiveFour : (fun ε : ℝ ↦ ε ^ 5) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 4) :=
    (Asymptotics.isLittleO_pow_pow hfourFive).isBigO
  have hpowerSixFive : (fun ε : ℝ ↦ ε ^ 6) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) :=
    (Asymptotics.isLittleO_pow_pow hfiveSix).isBigO
  have hshapeCorrection : (fun ε : ℝ ↦ (9 / 5) * ε ^ 4) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 4) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (𝓝 0)).const_mul_left (9 / 5)
  have hscaleCorrection : (fun ε : ℝ ↦ (5 / 4) * ε ^ 5) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 5) (𝓝 0)).const_mul_left (5 / 4)
  constructor
  · apply ((hpJet.trans hpowerFiveFour).sub hshapeCorrection).congr'
    · filter_upwards [] with ε
      ring
    · rfl
  · constructor
    · exact hhJet.trans hpowerFiveFour
    · apply ((hscaleJet.trans hpowerSixFive).add hscaleCorrection).congr'
      · filter_upwards [] with ε
        ring
      · rfl

/-- the actual two-stage spectral recovery
is the source signed square-root scale update and its two transverse coordinates. -/

theorem twoStepActualRecovery :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.1 →
      DFP.TwoLeg.stateMap x =
        (Real.sqrt (DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).1,
          (DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).2,
          (DFP.SecondLeg.eigenvalues x.1 x.2.1 x.2.2).2) := by
  exact DFP.TwoLeg.stateMap_eventuallyEq_recovered

/-- the source fixed-scale alternating
controls have exact directional curvature ratios `1/3` and `2/3`. -/

theorem alternatingCurvatureRatios (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    |(DFP.TwoPhaseOrbit.State.firstStep s h).nextGradient ⬝ᵥ
          (DFP.TwoPhaseOrbit.State.firstStep s h).displacement| /
        |(DFP.TwoPhaseOrbit.State.firstStep s h).gradient ⬝ᵥ
          (DFP.TwoPhaseOrbit.State.firstStep s h).displacement| = 1 / 3 ∧
      |(DFP.TwoPhaseOrbit.State.secondStep s h).nextGradient ⬝ᵥ
          (DFP.TwoPhaseOrbit.State.secondStep s h).displacement| /
        |(DFP.TwoPhaseOrbit.State.secondStep s h).gradient ⬝ᵥ
          (DFP.TwoPhaseOrbit.State.secondStep s h).displacement| = 2 / 3 := by
  have hfirstTau : (DFP.TwoPhaseOrbit.State.firstStep s h).tau ≤ 1 := by
    rw [DFP.TwoPhaseOrbit.State.firstStep_tau, TwoPhaseControls.first_tau]
    norm_num
  have hsecondTau : (DFP.TwoPhaseOrbit.State.secondStep s h).tau ≤ 1 := by
    rw [DFP.TwoPhaseOrbit.State.secondStep_tau, TwoPhaseControls.second_tau]
    norm_num
  constructor
  · rw [oneStepCurvatureRatio _ hfirstTau, DFP.TwoPhaseOrbit.State.firstStep_tau,
      TwoPhaseControls.first_tau]
    norm_num
  · rw [oneStepCurvatureRatio _ hsecondTau, DFP.TwoPhaseOrbit.State.secondStep_tau,
      TwoPhaseControls.second_tau]
    norm_num

/-- a supplied invariant C⁷ source graph
bundles as the existing SlowCurve with its Taylor coefficients DERIVED from invariance. -/

theorem invariantGraphSlowCurve (p h : ℝ → ℝ)
    (hsmooth : ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0)
    (hbase : (p 0, h 0) = (2, 1))
    (htangent : HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0)
    (hinvariant : (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
      (fun ε ↦
        let nextScale := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
        (nextScale, p nextScale, h nextScale))) :
    ∃ curve : DFP.TwoLeg.SlowCurve, curve.shape = p ∧ curve.high = h := by
  obtain ⟨hp, hh, _⟩ := invariantGraphTaylorJets p h hsmooth hbase htangent hinvariant
  refine ⟨DFP.TwoLeg.SlowCurve.ofAsymptotics p h hp hh hinvariant, ?_, ?_⟩
  · exact DFP.TwoLeg.SlowCurve.ofAsymptotics_shape p h hp hh hinvariant
  · exact DFP.TwoLeg.SlowCurve.ofAsymptotics_high p h hp hh hinvariant

/-- the actual amplitude multiplier on a
supplied source slow curve has coefficient `−13/2` and a uniform sixth-order remainder.
This is conditional support for cm-scale-and-angle. -/

theorem slowCurveAmplitudeExpansion (curve : DFP.TwoLeg.SlowCurve) :
    (fun ε : ℝ ↦
      (DFP.TwoLeg.observableMap (ε, curve.shape ε, curve.high ε)).amplitudeRatio -
        (1 - (13 / 2) * ε ^ 4)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 6) := by
  exact DFP.TwoLeg.slowCurveAmplitudeDrift curve.shape curve.high curve.isInvariant
    curve.shapeRemainder curve.highRemainder

/-- the actual two-stage center cancellation
has the source coefficient `−116/5`, uniformly BEFORE the initial scale is chosen.
This is conditional support for cm-center-cancellation. -/

theorem slowCurveCenterCancellation (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ C > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar, ∀ j : ℕ,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
        let state := orbit.state j
        ‖(orbit.state (j + 1)).center - state.center +
            ((116 / 5) * state.amplitude * state.ε ^ 6) • state.lowVector‖ ≤
          C * state.amplitude * state.ε ^ 7 := by
  exact DFP.TwoPhaseOrbit.slowCurveFullCenterDrift curve.shape curve.high
    curve.isInvariant curve.shapeRemainder curve.highRemainder

/-- the actual first-stage center change
on a supplied source slow curve is uniformly cubic in the cycle scale. -/

theorem slowCurveHalfCenterBound (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ C > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar, ∀ j : ℕ,
        let state := (DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀).state j
        ‖state.halfCenterDisplacement‖ ≤ C * state.amplitude * state.ε ^ 3 := by
  exact DFP.TwoPhaseOrbit.slowCurveHalfCenterDisplacementBound curve.shape curve.high
    curve.isInvariant curve.shapeRemainder curve.highRemainder

/-- the actual unwrapped source frame has
increment `−3ε² + O(ε⁴)` with one constant for all small initial scales. -/

theorem slowCurveFrameRotation (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ C > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar, ∀ j : ℕ,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
        |orbit.frameAngle (j + 1) - orbit.frameAngle j +
            3 * (orbit.state j).ε ^ 2| ≤ C * (orbit.state j).ε ^ 4 := by
  exact DFP.TwoPhaseOrbit.slowCurveFrameRotation curve.shape curve.high
    curve.isInvariant curve.shapeRemainder curve.highRemainder

/-- the scale coordinate of the physical
source orbit is exactly the scale of the iterated normalized map. -/

theorem orbitScale_eq_iterate (p h : ℝ → ℝ) (ε₀ : ℝ) (j : ℕ) :
    ((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state j).ε =
      (DFP.TwoLeg.stateMap^[j] (ε₀, p ε₀, h ε₀)).1 := by
  have hcoordinates := DFP.TwoPhaseOrbit.ofSlowCurve_coordinates p h ε₀ j
  simpa only [DFP.TwoPhaseOrbit.State.coordinates_def] using congrArg Prod.fst hcoordinates

/-- the source inverse-cubic comparison scale
converges to zero. -/

theorem inverseCubicScale_tendsto_zero :
    Tendsto (fun j : ℕ ↦ ((9 / 2 : ℝ) * (j : ℝ)) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
  have hcoefficient : (0 : ℝ) < 9 / 2 := by norm_num
  have hexponent : (0 : ℝ) < 1 / 3 := by norm_num
  have hbase : Tendsto (fun j : ℕ ↦ (9 / 2 : ℝ) * (j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hcoefficient
  convert (tendsto_rpow_neg_atTop hexponent).comp hbase using 1
  funext j
  simp only [Function.comp_apply]
  congr 1
  ring

/-- every sufficiently small actual orbit
of a supplied source slow curve has the source inverse-cubic scale asymptotic. -/

theorem slowCurveScaleAsymptotic (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar > 0, ∀ ε₀ ∈ Set.Ioc 0 εbar,
      (fun j : ℕ ↦ ((DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀).state j).ε)
        ~[atTop] (fun j : ℕ ↦ ((9 / 2 : ℝ) * (j : ℝ)) ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨εbar, hεbar, hscale⟩ := DFP.TwoLeg.slowCurveScaleAsymptotic curve.shape curve.high
    curve.isInvariant curve.shapeRemainder curve.highRemainder
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀
  simpa only [orbitScale_eq_iterate] using hscale ε₀ hε₀

/-- a supplied source slow curve gives
positive limiting amplitude, coefficient `13/3`, convergent centers, and a
uniform cubic center tail. The amplitude statement here is asymptotic equivalence;
it does not assert the stronger quadratic amplitude remainder in cm-limiting-scales. -/

theorem slowCurveLimitingScales (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ K > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
        ∃ Glim > 0, ∃ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) ∧
          (fun j : ℕ ↦ (orbit.state j).amplitude - Glim) ~[atTop]
            (fun j : ℕ ↦ (13 / 3 : ℝ) * Glim * (orbit.state j).ε) ∧
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) ∧
          ∀ j : ℕ, ‖(orbit.state j).center - Clim‖ + ‖(orbit.state j).middleCenter - Clim‖ ≤
            K * (orbit.state j).ε ^ 3 := by
  obtain ⟨ηAmplitude, hηAmplitude, hamplitude⟩ :=
    DFP.TwoPhaseOrbit.slowCurveAmplitudeAsymptotics curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηCenter, hηCenter, hcenter⟩ :=
    DFP.TwoPhaseOrbit.slowCurveCenterTendsto curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηTail, hηTail, K, hK, htail⟩ :=
    DFP.TwoPhaseOrbit.slowCurveCenterTailUniformBound curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  let εbar := min ηAmplitude (min ηCenter ηTail)
  have hεbar : εbar ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
    constructor
    · exact lt_min hηAmplitude (lt_min hηCenter.1 hηTail.1)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hηCenter.2
  refine ⟨εbar, hεbar, K, hK, ?_⟩
  intro ε₀ hε₀
  have hεAmplitude : ε₀ ∈ Set.Ioc 0 ηAmplitude :=
    ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεCenter : ε₀ ∈ Set.Ioc 0 ηCenter :=
    ⟨hε₀.1, hε₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεTail : ε₀ ∈ Set.Ioc 0 ηTail :=
    ⟨hε₀.1, hε₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Glim, hGlim, hGlimLimit, hfirstOrder⟩ := hamplitude ε₀ hεAmplitude
  obtain ⟨Clim, hClimLimit⟩ := hcenter ε₀ hεCenter
  exact ⟨Glim, hGlim, Clim, hGlimLimit, hfirstOrder, hClimLimit,
    htail ε₀ hεTail Clim hClimLimit⟩

/-- the source frame angle is strictly
decreasing, diverges, and has vanishing steps; Nat.find first crossings on successive
turns approach every target angle. This is conditional support from a supplied SlowCurve. -/

theorem slowCurveFrameFirstCrossings (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      StrictAnti orbit.frameAngle ∧ Tendsto orbit.frameAngle atTop atBot ∧
      Tendsto (fun j : ℕ ↦ orbit.frameAngle j - orbit.frameAngle (j + 1)) atTop (𝓝 0) ∧
      ∀ θ : ℝ, ∃ j : ℕ → ℕ, ∃ m : ℕ → ℤ, StrictMono j ∧
        Tendsto (fun i ↦ orbit.frameAngle (j i) + m i * (2 * Real.pi)) atTop (𝓝 θ) := by
  obtain ⟨ηRotation, hηRotation, C, hC, hrotation⟩ := slowCurveFrameRotation curve
  obtain ⟨ηDivergence, hηDivergence, hdivergence⟩ :=
    DFP.TwoPhaseOrbit.slowCurveFrameAngleTendstoAtBot curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηGraph, hηGraph, hgraph⟩ :=
    DFP.TwoLeg.slowCurveForwardOrbitOnGraph curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηScale, hηScale, hscale⟩ := slowCurveScaleAsymptotic curve
  let εbar := min ηRotation (min ηDivergence (min ηGraph
    (min ηScale (min 1 (1 / (C + 1))))))
  have hden : 0 < C + 1 := by linarith
  have hεbarPos : 0 < εbar := by
    exact lt_min hηRotation.1 (lt_min hηDivergence.1 (lt_min hηGraph.1
      (lt_min hηScale (lt_min zero_lt_one (one_div_pos.mpr hden)))))
  have hεbarLt : εbar < 1 / 4 := (min_le_left _ _).trans_lt hηRotation.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hsmall : ε₀ ≤ ηRotation ∧ ε₀ ≤ ηDivergence ∧ ε₀ ≤ ηGraph ∧
      ε₀ ≤ ηScale ∧ ε₀ ≤ 1 ∧ ε₀ ≤ 1 / (C + 1) := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεRotation : ε₀ ∈ Set.Ioc 0 ηRotation := ⟨hε₀.1, hsmall.1⟩
  have hεDivergence : ε₀ ∈ Set.Ioc 0 ηDivergence := ⟨hε₀.1, hsmall.2.1⟩
  have hεGraph : ε₀ ∈ Set.Ioc 0 ηGraph := ⟨hε₀.1, hsmall.2.2.1⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale := ⟨hε₀.1, hsmall.2.2.2.1⟩
  have hscaleRange (j : ℕ) : 0 < (orbit.state j).ε ∧ (orbit.state j).ε ≤ ε₀ := by
    simpa only [orbit, orbitScale_eq_iterate, Set.mem_Ioc] using (hgraph ε₀ hεGraph j).2
  have hscaleZero : Tendsto (fun j : ℕ ↦ (orbit.state j).ε) atTop (𝓝 0) :=
    (hscale ε₀ hεScale).symm.tendsto_nhds inverseCubicScale_tendsto_zero
  have hstrict : StrictAnti orbit.frameAngle := by
    apply strictAnti_nat_of_succ_lt
    intro j
    have hεPos := (hscaleRange j).1
    have hεOne : (orbit.state j).ε ≤ 1 := (hscaleRange j).2.trans hsmall.2.2.2.2.1
    have hεDen : (orbit.state j).ε ≤ 1 / (C + 1) :=
      (hscaleRange j).2.trans hsmall.2.2.2.2.2
    have hmul : (orbit.state j).ε * (C + 1) ≤ 1 := (le_div_iff₀ hden).mp hεDen
    have hεSquare : (orbit.state j).ε ^ 2 ≤ (orbit.state j).ε := by
      nlinarith
    have hquadratic : C * (orbit.state j).ε ^ 2 ≤ 1 := by
      nlinarith
    have hquartic : C * (orbit.state j).ε ^ 4 ≤ (orbit.state j).ε ^ 2 := by
      calc
        C * (orbit.state j).ε ^ 4 =
            (C * (orbit.state j).ε ^ 2) * (orbit.state j).ε ^ 2 := by ring
        _ ≤ 1 * (orbit.state j).ε ^ 2 :=
          mul_le_mul_of_nonneg_right hquadratic (sq_nonneg _)
        _ = (orbit.state j).ε ^ 2 := one_mul _
    have hbound := (abs_le.mp (hrotation ε₀ hεRotation j)).2
    have hsquarePos : 0 < (orbit.state j).ε ^ 2 := pow_pos hεPos 2
    nlinarith
  have hbot : Tendsto orbit.frameAngle atTop atBot := hdivergence ε₀ hεDivergence
  have hupperZero : Tendsto
      (fun j : ℕ ↦ 3 * (orbit.state j).ε ^ 2 + C * (orbit.state j).ε ^ 4)
      atTop (𝓝 0) := by
    have hraw := ((hscaleZero.pow 2).const_mul 3).add ((hscaleZero.pow 4).const_mul C)
    simpa using hraw
  have hdropNonneg : ∀ j : ℕ, 0 ≤ orbit.frameAngle j - orbit.frameAngle (j + 1) := by
    intro j
    exact sub_nonneg.mpr (hstrict (Nat.lt_succ_self j)).le
  have hdropUpper : ∀ j : ℕ, orbit.frameAngle j - orbit.frameAngle (j + 1) ≤
      3 * (orbit.state j).ε ^ 2 + C * (orbit.state j).ε ^ 4 := by
    intro j
    have hbound : -(C * (orbit.state j).ε ^ 4) ≤
        orbit.frameAngle (j + 1) - orbit.frameAngle j + 3 * (orbit.state j).ε ^ 2 := by
      simpa only [orbit] using (abs_le.mp (hrotation ε₀ hεRotation j)).1
    linarith
  have hstep : Tendsto
      (fun j : ℕ ↦ orbit.frameAngle j - orbit.frameAngle (j + 1)) atTop (𝓝 0) :=
    squeeze_zero hdropNonneg hdropUpper hupperZero
  refine ⟨hstrict, hbot, hstep, ?_⟩
  intro θ
  have hperiod : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  exact Real.existsSubseqAddIntMulTendsto (2 * Real.pi) hperiod hstrict hbot hstep θ

/-- the actual centered source map admits
canonical C⁸ cutoff data for its zero-start graph transform. The fixed rational
rates are chosen before the cutoff and before any initial orbit scale; no
fixed-graph regularity theorem is used. -/

theorem sourceCutoffData :
    ∃ d : LocalInvariantGraph.MetricGraphTransformData (ℝ × ℝ),
      d.nu = 8 ∧ d.L = stableDerivative ∧ d.slope = 1 / 2 ∧
      d.epsilon = 1 / 1000 ∧ d.lower = 999 / 1000 ∧ d.linearRate = 8 / 9 ∧
      HasFDerivAt d.R (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) (0, 0) ∧
      centeredStateMap =ᶠ[𝓝 (0, 0)] LocalInvariantGraph.metricCenterStableMap d ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 8 →
        ((d.linearRate : ℝ) + (d.epsilon : ℝ) * (1 + (d.slope : ℝ))) *
          (d.lower : ℝ)⁻¹ ^ r < 1 := by
  let epsilon : NNReal := 1 / 1000
  let lower : NNReal := 999 / 1000
  let linearRate : NNReal := 8 / 9
  let slope : NNReal := 1 / 2
  have hν : 2 ≤ 8 := by norm_num
  have hνone : 1 ≤ 8 := by norm_num
  have hepsilon : 0 < epsilon := by norm_num [epsilon]
  have hlower : 0 < lower := by norm_num [lower]
  have hadd : lower + epsilon = 1 := by norm_num [lower, epsilon]
  have hslopeOne : slope ≤ 1 := by norm_num [slope]
  have hepsilonOne : epsilon < 1 := by norm_num [epsilon]
  have hlinearRate : linearRate < 1 := by norm_num [linearRate]
  have hslope : (linearRate * slope + epsilon) * lower⁻¹ ≤ slope := by
    have hreal : (((linearRate * slope + epsilon) * lower⁻¹ : NNReal) : ℝ) ≤
        (slope : ℝ) := by
      norm_num [linearRate, slope, epsilon, lower]
    exact_mod_cast hreal
  have hrate : LocalInvariantGraph.metricGraphTransformRate lower linearRate epsilon slope < 1 := by
    have hreal : (LocalInvariantGraph.metricGraphTransformRate lower linearRate epsilon slope : ℝ)
        < 1 := by
      rw [LocalInvariantGraph.metricGraphTransformRate_coe]
      norm_num [linearRate, slope, epsilon, lower]
    exact_mod_cast hreal
  have hL : ‖stableDerivative‖ ≤ (linearRate : ℝ) := by
    have hcompare : (7 / 9 : ℝ) ≤ (linearRate : ℝ) := by norm_num [linearRate]
    exact stableDerivative_norm_le.trans hcompare
  have hNzero := LocalInvariantGraph.centerStable_remainder_zero centeredStateMap
    stableDerivative centeredStateMap_zero
  have hNderiv := LocalInvariantGraph.centerStable_remainder_hasFDerivAt_zero
    centeredStateMap stableDerivative centeredStateMap_hasFDerivAt
  have hNsmooth := LocalInvariantGraph.centerStable_remainder_contDiffAt 8
    centeredStateMap stableDerivative centeredStateMap_analyticAt.contDiffAt
  obtain ⟨R, hRsmooth, hRsupport, hRzero, hRLip, hRderiv, hRgerm⟩ :=
    LocalInvariantGraph.cutoffRemainderWithZeroDerivative 8
      (fun x ↦ centeredStateMap x - LocalCutoff.centerStable stableDerivative x)
      hνone hNsmooth hNzero hNderiv hepsilon
  obtain ⟨stableBound, hstableBound⟩ :=
    LocalInvariantGraph.exists_stableCoordinateBound R hRsmooth.continuous hRsupport
  have hlinearRateReal : (linearRate : ℝ) < 1 := by exact_mod_cast hlinearRate
  obtain ⟨radius, hradius⟩ := LocalInvariantGraph.metricRadius_bound hlinearRateReal
  have hcenter : ∀ ξ : SmallLipschitzGraph (ℝ × ℝ) radius slope,
      Function.Bijective (fun u ↦ u + (R (u, ξ u)).1) := by
    intro ξ
    obtain ⟨homeomorph, hhomeomorph⟩ :=
      LocalInvariantGraph.exists_centerProjectionHomeomorph R hRLip ξ hslopeOne hepsilonOne
    rw [← hhomeomorph]
    exact homeomorph.bijective
  have hinverse : ∀ ξ : SmallLipschitzGraph (ℝ × ℝ) radius slope,
      LipschitzWith lower⁻¹ (Function.invFun (fun u ↦ u + (R (u, ξ u)).1)) := by
    intro ξ
    exact LocalInvariantGraph.lipschitzWith_invFun_centerProjection R hRLip ξ
      hslopeOne lower hlower hadd
  have hinverseDistance : ∀ (ξ ζ : SmallLipschitzGraph (ℝ × ℝ) radius slope) (v : ℝ),
      dist (Function.invFun (fun u ↦ u + (R (u, ξ u)).1) v)
          (Function.invFun (fun u ↦ u + (R (u, ζ u)).1) v) ≤
        (lower⁻¹ : ℝ) * (epsilon : ℝ) * dist ξ ζ := by
    intro ξ ζ v
    exact LocalInvariantGraph.dist_invFun_centerProjection_le R hRLip ξ ζ
      hslopeOne lower hlower hadd v
  let d := LocalInvariantGraph.metricGraphTransformData_of_cutoff 8 R stableDerivative
    radius slope epsilon lower linearRate stableBound hν hRsmooth hRsupport hRzero hRLip
    hslopeOne hlower hadd hcenter hinverse hinverseDistance hL hlinearRate hstableBound
    hradius hslope hrate
  have hmodel := LocalInvariantGraph.centerStable_remainder_germ centeredStateMap
    stableDerivative R hRgerm
  have hdR : d.R = R := by rfl
  have hdL : d.L = stableDerivative := by rfl
  have hmodelGerm : centeredStateMap =ᶠ[𝓝 (0, 0)]
      LocalInvariantGraph.metricCenterStableMap d := by
    filter_upwards [hmodel.symm] with x hx
    rw [LocalInvariantGraph.metricCenterStableMap_eq, hdR, hdL]
    exact hx
  refine ⟨d, rfl, hdL, rfl, rfl, rfl, rfl, ?_, hmodelGerm, ?_⟩
  · rw [hdR]
    exact hRderiv
  · intro r hrOne hrEight
    have hdSlope : d.slope = 1 / 2 := by rfl
    have hdEpsilon : d.epsilon = 1 / 1000 := by rfl
    have hdLower : d.lower = 999 / 1000 := by rfl
    have hdRate : d.linearRate = 8 / 9 := by rfl
    rw [hdSlope, hdEpsilon, hdLower, hdRate]
    interval_cases r
    all_goals norm_num

/-- a C⁷ fixed graph of the exact source
cutoff transform transfers back to a tangent invariant graph of the original
stateMap. This support lemma differentiates invariance only AFTER regularity
has been supplied by the source uniform-iterate/Arzelà–Ascoli argument. -/

theorem invariantGraphOfSmoothFixedGraph
    (d : LocalInvariantGraph.MetricGraphTransformData (ℝ × ℝ))
    (hRderiv : HasFDerivAt d.R
      (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) (0, 0))
    (hgerm : centeredStateMap =ᶠ[𝓝 (0, 0)] LocalInvariantGraph.metricCenterStableMap d)
    (ζ : SmallLipschitzGraph (ℝ × ℝ) d.radius d.slope)
    (hfixed : d.transform ζ = ζ)
    (hsmooth : ContDiffAt ℝ 7 (ζ : ℝ → ℝ × ℝ) 0) :
    ∃ p h : ℝ → ℝ,
      ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0 ∧ (p 0, h 0) = (2, 1) ∧
      HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0 ∧
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let nextScale := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (nextScale, p nextScale, h nextScale)) := by
  have hzero : (ζ : ℝ → ℝ × ℝ) 0 = 0 := SmallLipschitzGraph.zero_apply ζ
  have hseven : (7 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hderivative : HasFDerivAt (ζ : ℝ → ℝ × ℝ)
      (fderiv ℝ (ζ : ℝ → ℝ × ℝ) 0) 0 :=
    (hsmooth.differentiableAt hseven).hasFDerivAt
  have hmodelZero := LocalInvariantGraph.metricCenterStableMap_zero d
  have hmodelDerivative :=
    LocalInvariantGraph.metricCenterStableMap_hasFDerivAt_of_zeroDerivative d hRderiv
  have hmodelInvariant := LocalInvariantGraph.metricFixedGraph_invariant d ζ hfixed
  have hrate : (d.linearRate : ℝ) < 1 := by exact_mod_cast d.hlinearRate
  have htangent := LocalInvariantGraph.tangent_zero_of_centerStable_invariant
    (ζ : ℝ → ℝ × ℝ) (fderiv ℝ (ζ : ℝ → ℝ × ℝ) 0)
    (LocalInvariantGraph.metricCenterStableMap d) d.L hzero hderivative
    hmodelZero hmodelDerivative hmodelInvariant (d.hL.trans_lt hrate)
  have htendsto : Tendsto (ζ : ℝ → ℝ × ℝ) (𝓝 0) (𝓝 0) := by
    simpa only [hzero] using hsmooth.continuousAt.tendsto
  have hpathTendsto : Tendsto (fun u : ℝ ↦ (u, ζ u)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [nhds_prod_eq, id_eq] using tendsto_id.prodMk htendsto
  have hsourceModel := hgerm.comp_tendsto hpathTendsto
  have hsourceInvariant :
      (fun u ↦ (centeredStateMap (u, ζ u)).2) =ᶠ[𝓝 0]
        (fun u ↦ ζ (centeredStateMap (u, ζ u)).1) := by
    filter_upwards [hmodelInvariant, hsourceModel] with u hu hmap
    dsimp only [Function.comp_apply] at hmap
    rw [hmap]
    exact hu
  let p : ℝ → ℝ := fun u ↦ (ζ u).1 + 2
  let h : ℝ → ℝ := fun u ↦ (ζ u).2 + 1
  have hgraphEq : (fun u ↦ (p u, h u)) = fun u ↦ ζ u + ((2, 1) : ℝ × ℝ) := by
    rfl
  refine ⟨p, h, ?_, ?_, ?_, ?_⟩
  · rw [hgraphEq]
    exact hsmooth.add contDiffAt_const
  · simp only [p, h, hzero, Prod.fst_zero, Prod.snd_zero, zero_add]
  · rw [hgraphEq]
    exact htangent.add_const (2, 1)
  · filter_upwards [hsourceInvariant] with u hu
    rw [centeredStateMap_apply] at hu
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · have hshape := congrArg Prod.fst hu
        dsimp only [p]
        dsimp only at hshape
        linarith
      · have hhigh := congrArg Prod.snd hu
        dsimp only [h]
        dsimp only at hhigh
        linarith

/-- Nat.find first-crossing subsequences
of a real angle lift approach every unit direction under actual planar rotation. -/

theorem rotationSubsequenceOfFirstCrossings (φ : ℕ → ℝ)
    (hcrossings : ∀ θ : ℝ, ∃ j : ℕ → ℕ, ∃ m : ℕ → ℤ, StrictMono j ∧
      Tendsto (fun i ↦ φ (j i) + m i * (2 * Real.pi)) atTop (𝓝 θ))
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun i ↦ EuclideanPlane.rotation (φ (j i))
        (WithLp.toLp 2 ![(1 : ℝ), 0])) atTop (𝓝 v) := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let θ : ℝ := (EuclideanPlane.orientation.oangle e v).toReal
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hangle : (θ : Real.Angle) = EuclideanPlane.orientation.oangle e v :=
    Real.Angle.coe_toReal _
  have hnorm : ‖e‖ = ‖v‖ := he.trans hv.symm
  have hrotation : EuclideanPlane.rotation (θ : Real.Angle) e = v := by
    rw [hangle]
    exact (EuclideanPlane.orientation.rotation_oangle_eq_iff_norm_eq e v).mpr hnorm
  obtain ⟨j, m, hj, hlimit⟩ := hcrossings θ
  have hcontinuous : Continuous (fun t : Real.Angle ↦ EuclideanPlane.rotation t e) := by
    simp only [EuclideanPlane.rotation_apply]
    exact (Real.Angle.continuous_cos.smul continuous_const).add
      (Real.Angle.continuous_sin.smul continuous_const)
  have hrotationLimit := ((hcontinuous.comp Real.Angle.continuous_coe).tendsto θ).comp hlimit
  have hperiod (i : ℕ) :
      ((φ (j i) + m i * (2 * Real.pi) : ℝ) : Real.Angle) = (φ (j i) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.intCast_mul_eq_zsmul]
    simp only [Real.Angle.coe_two_pi, smul_zero, add_zero]
  refine ⟨j, hj, ?_⟩
  dsimp only [Function.comp_apply] at hrotationLimit
  rw [hrotation] at hrotationLimit
  apply hrotationLimit.congr'
  filter_upwards [] with i
  exact congrArg (fun angle : Real.Angle ↦ EuclideanPlane.rotation angle e) (hperiod i)

/-- a sequence approaching the source rotating
circle has EXACTLY that circle as its cluster set when its angle lift has the
source first-crossing subsequences. No compactness existence argument is used. -/

theorem clusterSetOfRotatingCircle (x : ℕ → EuclideanSpace ℝ (Fin 2)) (φ : ℕ → ℝ)
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ) (hG : 0 < G)
    (hcrossings : ∀ θ : ℝ, ∃ j : ℕ → ℕ, ∃ m : ℕ → ℤ, StrictMono j ∧
      Tendsto (fun i ↦ φ (j i) + m i * (2 * Real.pi)) atTop (𝓝 θ))
    (herror : Tendsto (fun n ↦ ‖x n - (C + G • EuclideanPlane.rotation (φ n)
      (WithLp.toLp 2 ![(1 : ℝ), 0]))‖) atTop (𝓝 0)) :
    {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop x} =
      DFP.TwoPhaseOrbit.limitCircle C G := by
  let model : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    C + G • EuclideanPlane.rotation (φ n) (WithLp.toLp 2 ![(1 : ℝ), 0])
  have hnormModel (n : ℕ) : ‖model n - C‖ = G := by
    simp [model, norm_smul, Real.norm_eq_abs, abs_of_pos hG,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hradialError (n : ℕ) : |‖x n - C‖ - G| ≤ ‖x n - model n‖ := by
    rw [← hnormModel n]
    have hnormalized : (x n - C) - (model n - C) = x n - model n := by abel
    simpa only [hnormalized] using abs_norm_sub_norm_le (x n - C) (model n - C)
  have hradialZero : Tendsto (fun n ↦ ‖x n - C‖ - G) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      simpa only [Real.norm_eq_abs] using hradialError n
    · exact herror
  have hradial : Tendsto (fun n ↦ ‖x n - C‖) atTop (𝓝 G) := by
    simpa only [sub_add_cancel, zero_add] using hradialZero.add_const G
  have herrorVector : Tendsto (fun n ↦ x n - model n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herror
  ext z
  constructor
  · intro hcluster
    obtain ⟨j, hj, hjlimit⟩ := hcluster.tendsto_subseq
    have hnormLimit := (hjlimit.sub_const C).norm
    have hnorm : ‖z - C‖ = G := tendsto_nhds_unique hnormLimit
      (hradial.comp hj.tendsto_atTop)
    rw [DFP.TwoPhaseOrbit.limitCircle_eq_sphere C G hG, Metric.mem_sphere, dist_eq_norm]
    exact hnorm
  · intro hcircle
    obtain ⟨v, hv, rfl⟩ := DFP.TwoPhaseOrbit.mem_limitCircle.mp hcircle
    obtain ⟨j, hj, hrotation⟩ := rotationSubsequenceOfFirstCrossings φ hcrossings v hv
    have hmodel : Tendsto (fun i ↦ model (j i)) atTop (𝓝 (C + G • v)) := by
      exact tendsto_const_nhds.add (tendsto_const_nhds.smul hrotation)
    have hpoint : Tendsto (fun i ↦ x (j i)) atTop (𝓝 (C + G • v)) := by
      have hsum := (herrorVector.comp hj.tendsto_atTop).add hmodel
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hsum
    exact hpoint.mapClusterPt.of_comp hj.tendsto_atTop

/-- the physical low direction is the first
column of the actual eigenframe, equivalently its action on `(1,0)`. -/

theorem lowVector_eq_frameBasis (s : DFP.TwoPhaseOrbit.State) :
    s.lowVector = WithLp.toLp 2 (s.frame *ᵥ ![(1 : ℝ), 0]) := by
  ext i
  rw [DFP.TwoPhaseOrbit.State.lowVector_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- an oriented physical eigenframe has a
unit low direction. -/

theorem lowVector_norm (s : DFP.TwoPhaseOrbit.State)
    (hframe : s.frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : ‖s.lowVector‖ = 1 := by
  rw [lowVector_eq_frameBasis,
    Matrix.norm_toLp_mulVec_eq_of_mem_specialOrthogonalGroup _ hframe]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- the actual gradient differs from its
low-direction component by exactly the high coordinate `G*p*ε²` in norm. -/

theorem gradientLowVector_error (s : DFP.TwoPhaseOrbit.State)
    (hframe : s.frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖s.gradient - s.amplitude • s.lowVector‖ =
      |s.amplitude| * |s.p * s.ε ^ 2| := by
  have hcoordinates : (![(1 : ℝ), s.p * s.ε ^ 2] : Fin 2 → ℝ) - ![(1 : ℝ), 0] =
      ![(0 : ℝ), s.p * s.ε ^ 2] := by
    ext i
    fin_cases i
    · simp
    · simp
  rw [DFP.TwoPhaseOrbit.State.gradient_def, lowVector_eq_frameBasis,
    ← smul_sub, ← WithLp.toLp_sub, ← Matrix.mulVec_sub, hcoordinates,
    norm_smul, Real.norm_eq_abs,
    Matrix.norm_toLp_mulVec_eq_of_mem_specialOrthogonalGroup _ hframe]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- physical source states lie on the
supplied slow curve and retain positive decreasing cycle scales. -/

theorem slowCurveStateOnGraph (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar, ∀ j : ℕ,
      let state := (DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀).state j
      (state.p, state.h) = (curve.shape state.ε, curve.high state.ε) ∧
        0 < state.ε ∧ state.ε ≤ ε₀ := by
  obtain ⟨εbar, hεbar, hgraph⟩ :=
    DFP.TwoLeg.slowCurveForwardOrbitOnGraph curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀ j
  have hcoordinates := DFP.TwoPhaseOrbit.ofSlowCurve_coordinates curve.shape curve.high ε₀ j
  rw [DFP.TwoPhaseOrbit.State.coordinates_def] at hcoordinates
  have hstateGraph := (hgraph ε₀ hε₀ j).1
  rw [← hcoordinates] at hstateGraph
  have hstateRange := (hgraph ε₀ hε₀ j).2
  rw [← hcoordinates] at hstateRange
  exact ⟨congrArg Prod.snd hstateGraph, hstateRange⟩

/-- the exact spectral representation
approaches its rotating low-direction circle whenever the source scale,
amplitude, shape and center have their derived limits. -/

theorem pointLowVectorApproximation (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ)
    (hframe : ∀ j, (orbit.state j).frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hscale : Tendsto (fun j ↦ (orbit.state j).ε) atTop (𝓝 0))
    (hshape : Tendsto (fun j ↦ (orbit.state j).p) atTop (𝓝 2))
    (hamplitude : Tendsto (fun j ↦ (orbit.state j).amplitude) atTop (𝓝 G))
    (hcenter : Tendsto (fun j ↦ (orbit.state j).center) atTop (𝓝 C)) :
    Tendsto (fun j ↦ ‖(orbit.state j).point -
      (C + G • (orbit.state j).lowVector)‖) atTop (𝓝 0) := by
  have hcenterNorm : Tendsto (fun j ↦ ‖(orbit.state j).center - C‖) atTop (𝓝 0) := by
    simpa using (hcenter.sub_const C).norm
  have hhighNorm : Tendsto
      (fun j ↦ |(orbit.state j).amplitude| * |(orbit.state j).p * (orbit.state j).ε ^ 2|)
      atTop (𝓝 0) := by
    have hraw := (hamplitude.mul (hshape.mul (hscale.pow 2))).abs
    simpa only [zero_pow (Nat.succ_ne_zero 1), mul_zero, abs_zero, abs_mul] using hraw
  have hamplitudeNorm : Tendsto (fun j ↦ |(orbit.state j).amplitude - G|) atTop (𝓝 0) := by
    simpa using (hamplitude.sub_const G).abs
  have hupper : Tendsto
      (fun j ↦ ‖(orbit.state j).center - C‖ +
        |(orbit.state j).amplitude| * |(orbit.state j).p * (orbit.state j).ε ^ 2| +
        |(orbit.state j).amplitude - G|) atTop (𝓝 0) := by
    simpa using (hcenterNorm.add hhighNorm).add hamplitudeNorm
  have hbound (j : ℕ) :
      ‖(orbit.state j).point - (C + G • (orbit.state j).lowVector)‖ ≤
        ‖(orbit.state j).center - C‖ +
          |(orbit.state j).amplitude| * |(orbit.state j).p * (orbit.state j).ε ^ 2| +
          |(orbit.state j).amplitude - G| := by
    let state := orbit.state j
    have hdecomposition : state.point - (C + G • state.lowVector) =
        (state.center - C) + (state.gradient - state.amplitude • state.lowVector) +
          (state.amplitude - G) • state.lowVector := by
      rw [DFP.TwoPhaseOrbit.State.center_def]
      module
    rw [hdecomposition]
    calc
      ‖(state.center - C) + (state.gradient - state.amplitude • state.lowVector) +
          (state.amplitude - G) • state.lowVector‖ ≤
        ‖state.center - C‖ + ‖state.gradient - state.amplitude • state.lowVector‖ +
          ‖(state.amplitude - G) • state.lowVector‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖state.center - C‖ + |state.amplitude| * |state.p * state.ε ^ 2| +
          |state.amplitude - G| := by
        rw [gradientLowVector_error state (hframe j), norm_smul, Real.norm_eq_abs,
          lowVector_norm state (hframe j), mul_one]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hupper

/-- the actual even and odd endpoints have
the full source circle as cluster set when the derived spectral errors vanish
and the SOURCE eigenframe has first-crossing subsequences. -/

theorem endpointCircleFromSourceFrame (orbit : DFP.TwoPhaseOrbit) (φ : ℕ → ℝ)
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ) (hG : 0 < G)
    (hframe : ∀ j, (orbit.state j).frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hscale : Tendsto (fun j ↦ (orbit.state j).ε) atTop (𝓝 0))
    (hshape : Tendsto (fun j ↦ (orbit.state j).p) atTop (𝓝 2))
    (hamplitude : Tendsto (fun j ↦ (orbit.state j).amplitude) atTop (𝓝 G))
    (hcenter : Tendsto (fun j ↦ (orbit.state j).center) atTop (𝓝 C))
    (hsteps : Tendsto (fun j ↦ ‖(orbit.state j).firstDisplacement‖) atTop (𝓝 0))
    (hrepresentation : ∀ j, (orbit.state j).lowVector =
      EuclideanPlane.rotation (φ j) (WithLp.toLp 2 ![(1 : ℝ), 0]))
    (hcrossings : ∀ θ : ℝ, ∃ j : ℕ → ℕ, ∃ m : ℕ → ℤ, StrictMono j ∧
      Tendsto (fun i ↦ φ (j i) + m i * (2 * Real.pi)) atTop (𝓝 θ)) :
    {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop orbit.endpoint} =
      DFP.TwoPhaseOrbit.limitCircle C G := by
  let model : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦
    C + G • EuclideanPlane.rotation (φ j) (WithLp.toLp 2 ![(1 : ℝ), 0])
  have hevenError : Tendsto (fun j ↦ ‖(orbit.state j).point - model j‖) atTop (𝓝 0) := by
    have hraw := pointLowVectorApproximation orbit C G hframe hscale hshape hamplitude hcenter
    apply hraw.congr'
    filter_upwards [] with j
    rw [hrepresentation j]
  have hoddBound (j : ℕ) :
      ‖orbit.endpoint (2 * j + 1) - model j‖ ≤
        ‖(orbit.state j).firstDisplacement‖ + ‖(orbit.state j).point - model j‖ := by
    rw [DFP.TwoPhaseOrbit.endpoint_odd, DFP.TwoPhaseOrbit.State.middlePoint_def]
    have hnormalize : (orbit.state j).point + (orbit.state j).firstDisplacement - model j =
        (orbit.state j).firstDisplacement + ((orbit.state j).point - model j) := by abel
    rw [hnormalize]
    exact norm_add_le _ _
  have hoddError : Tendsto (fun j ↦ ‖orbit.endpoint (2 * j + 1) - model j‖)
      atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun j ↦ ‖(orbit.state j).firstDisplacement‖ + ‖(orbit.state j).point - model j‖)
        atTop (𝓝 0) := by
      simpa using hsteps.add hevenError
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hoddBound hupper
  let liftedAngle : ℕ → ℝ := fun k ↦ φ (k / 2)
  have hfullError : Tendsto (fun k ↦ ‖orbit.endpoint k -
      (C + G • EuclideanPlane.rotation (liftedAngle k) (WithLp.toLp 2 ![(1 : ℝ), 0]))‖)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_even_odd
    · simpa [liftedAngle, model, DFP.TwoPhaseOrbit.endpoint_even] using hevenError
    · have hdiv (j : ℕ) : (2 * j + 1) / 2 = j := by omega
      simpa [liftedAngle, model, hdiv] using hoddError
  have hfullCrossings : ∀ θ : ℝ, ∃ j : ℕ → ℕ, ∃ m : ℕ → ℤ, StrictMono j ∧
      Tendsto (fun i ↦ liftedAngle (j i) + m i * (2 * Real.pi)) atTop (𝓝 θ) := by
    intro θ
    obtain ⟨j, m, hj, hlimit⟩ := hcrossings θ
    refine ⟨fun i ↦ 2 * j i, m, ?_, ?_⟩
    · intro i k hik
      exact Nat.mul_lt_mul_of_pos_left (hj hik) Nat.two_pos
    · simpa [liftedAngle] using hlimit
  exact clusterSetOfRotatingCircle orbit.endpoint liftedAngle C G hG hfullCrossings hfullError

/-- every sufficiently small trajectory of
a supplied SOURCE slow curve has exactly its limiting circle as the cluster set
of ALL actual even and odd endpoints. The decisive subsequences are the source
frame's Nat.find first crossings, and the odd steps vanish. -/

theorem slowCurveCircleGeometry (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      ∃ Glim > 0, ∃ Clim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) ∧
        Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) ∧
        Tendsto orbit.frameAngle atTop atBot ∧
        {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop orbit.endpoint} =
          DFP.TwoPhaseOrbit.limitCircle Clim Glim := by
  obtain ⟨ηCrossing, hηCrossing, hcrossing⟩ := slowCurveFrameFirstCrossings curve
  obtain ⟨ηGraph, hηGraph, hgraph⟩ := slowCurveStateOnGraph curve
  obtain ⟨ηScale, hηScale, hscale⟩ := slowCurveScaleAsymptotic curve
  have heighth : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 4) := by norm_num
  obtain ⟨ηValid, hηValid, hvalid⟩ := DFP.TwoPhaseOrbit.ofSlowCurve_phaseValidity
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
    (1 / 8) heighth
  obtain ⟨ηFrame, hηFrame, hframe⟩ :=
    DFP.TwoPhaseOrbit.slowCurveFrameAngleRepresentsLowVector curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder (1 / 8) heighth
  obtain ⟨ηStep, hηStep, hstep⟩ := DFP.TwoPhaseOrbit.slowCurveFirstStepNormRemainder
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηLimits, hηLimits, K, hK, hlimits⟩ := slowCurveLimitingScales curve
  let εbar := min ηCrossing (min ηGraph (min ηScale (min ηValid
    (min ηFrame (min ηStep ηLimits)))))
  have hεbarPos : 0 < εbar := by
    exact lt_min hηCrossing.1 (lt_min hηGraph.1 (lt_min hηScale
      (lt_min hηValid.1 (lt_min hηFrame.1 (lt_min hηStep hηLimits.1)))))
  have hεbarLt : εbar < 1 / 4 := (min_le_left _ _).trans_lt hηCrossing.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hsmall : ε₀ ≤ ηCrossing ∧ ε₀ ≤ ηGraph ∧ ε₀ ≤ ηScale ∧ ε₀ ≤ ηValid ∧
      ε₀ ≤ ηFrame ∧ ε₀ ≤ ηStep ∧ ε₀ ≤ ηLimits := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεCrossing : ε₀ ∈ Set.Ioc 0 ηCrossing := ⟨hε₀.1, hsmall.1⟩
  have hεGraph : ε₀ ∈ Set.Ioc 0 ηGraph := ⟨hε₀.1, hsmall.2.1⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale := ⟨hε₀.1, hsmall.2.2.1⟩
  have hεValid : ε₀ ∈ Set.Ioc 0 ηValid := ⟨hε₀.1, hsmall.2.2.2.1⟩
  have hεFrame : ε₀ ∈ Set.Ioc 0 ηFrame := ⟨hε₀.1, hsmall.2.2.2.2.1⟩
  have hεStep : ε₀ ∈ Set.Ioc 0 ηStep := ⟨hε₀.1, hsmall.2.2.2.2.2.1⟩
  have hεLimits : ε₀ ∈ Set.Ioc 0 ηLimits := ⟨hε₀.1, hsmall.2.2.2.2.2.2⟩
  obtain ⟨Glim, hGlim, Clim, hamplitude, _, hcenter, _⟩ := hlimits ε₀ hεLimits
  have hscaleZero : Tendsto (fun j : ℕ ↦ (orbit.state j).ε) atTop (𝓝 0) :=
    (hscale ε₀ hεScale).symm.tendsto_nhds inverseCubicScale_tendsto_zero
  have hshapeZero : Tendsto curve.shape (𝓝 0) (𝓝 2) := by
    have hproject : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := by fun_prop
    have hlimit := (hproject.tendsto ((0, 2, 1) : ℝ × ℝ × ℝ)).comp
      curve.toSlowGraph.path_tendsto
    simpa only [Function.comp_def, DFP.TwoLeg.SlowGraph.path_apply] using hlimit
  have hshape : Tendsto (fun j : ℕ ↦ (orbit.state j).p) atTop (𝓝 2) := by
    apply (hshapeZero.comp hscaleZero).congr'
    filter_upwards [] with j
    exact (congrArg Prod.fst (hgraph ε₀ hεGraph j).1).symm
  have hsquareZero : Tendsto (fun j : ℕ ↦ (orbit.state j).ε ^ 2) atTop (𝓝 0) := by
    simpa using hscaleZero.pow 2
  have hstepRemainderZero : Tendsto
      (fun j : ℕ ↦ ‖(orbit.state j).firstDisplacement‖ / (orbit.state j).amplitude -
        2 * (orbit.state j).ε ^ 2) atTop (𝓝 0) :=
    (hstep ε₀ hεStep).isBigO.trans_tendsto hsquareZero
  have hquotientZero : Tendsto
      (fun j : ℕ ↦ ‖(orbit.state j).firstDisplacement‖ / (orbit.state j).amplitude)
      atTop (𝓝 0) := by
    have hsum := hstepRemainderZero.add (hsquareZero.const_mul 2)
    simpa only [sub_add_cancel, mul_zero, zero_add] using hsum
  have hstepZero : Tendsto (fun j : ℕ ↦ ‖(orbit.state j).firstDisplacement‖)
      atTop (𝓝 0) := by
    have hnormalize (j : ℕ) :
        ‖(orbit.state j).firstDisplacement‖ / (orbit.state j).amplitude *
          (orbit.state j).amplitude = ‖(orbit.state j).firstDisplacement‖ :=
      div_mul_cancel₀ _ (ne_of_gt (hvalid ε₀ hεValid j).amplitude_pos)
    have hproduct : Tendsto
        (fun j : ℕ ↦ ‖(orbit.state j).firstDisplacement‖ / (orbit.state j).amplitude *
          (orbit.state j).amplitude) atTop (𝓝 (0 * Glim)) :=
      hquotientZero.mul hamplitude
    simpa only [hnormalize, zero_mul] using hproduct
  have hinitial : (orbit.state 0).lowVector = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    rw [DFP.TwoPhaseOrbit.ofSlowCurve_zero, lowVector_eq_frameBasis,
      DFP.TwoPhaseOrbit.State.initial_frame]
    simp
  have hrepresentation (j : ℕ) : (orbit.state j).lowVector =
      EuclideanPlane.rotation (orbit.frameAngle j) (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
    have hraw : (orbit.state j).lowVector =
        EuclideanPlane.rotation (orbit.frameAngle j) (orbit.state 0).lowVector :=
      hframe ε₀ hεFrame j
    rw [hinitial] at hraw
    exact hraw
  have hcircle := endpointCircleFromSourceFrame orbit orbit.frameAngle Clim Glim hGlim
    (fun j ↦ (hvalid ε₀ hεValid j).frame_specialOrthogonal) hscaleZero hshape
    hamplitude hcenter hstepZero hrepresentation (hcrossing ε₀ hεCrossing).2.2.2
  exact ⟨Glim, hGlim, Clim, hamplitude, hcenter, (hcrossing ε₀ hεCrossing).2.1, hcircle⟩

/-- compensating the actual amplitude by
`1−(13/3)ε` cancels the leading quartic terms in the source scale and ratio recurrences. -/

theorem compensatedAmplitudeIdentity (a b x y : ℝ) (ha : a ≠ 0) :
    b * (1 - (13 / 3) * y) - a * (1 - (13 / 3) * x) =
      a * ((b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y) -
        (13 / 3) * (y - x + (3 / 2) * x ^ 4) + (169 / 6) * x ^ 4 * y) := by
  field_simp [ha]
  ring

/-- uniform fifth-order source ratio and
scale residuals give a fifth-order increment bound for the compensated amplitude. -/

theorem compensatedAmplitudeIncrement (a b x y M KG Kε : ℝ)
    (ha : 0 < a) (haM : a ≤ M) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hsmall : (13 / 3) * x ≤ 1 / 2) (hKG : 0 ≤ KG) (hKε : 0 ≤ Kε)
    (hratio : |b / a - 1 + (13 / 2) * x ^ 4| ≤ KG * x ^ 5)
    (hscale : |y - x + (3 / 2) * x ^ 4| ≤ Kε * x ^ 5) :
    |b * (1 - (13 / 3) * y) - a * (1 - (13 / 3) * x)| ≤
      (M * (KG + (13 / 3) * Kε + 169 / 6)) * x ^ 5 := by
  have hthirteen : (0 : ℝ) ≤ 13 / 3 := by norm_num
  have hleading : (0 : ℝ) ≤ 169 / 6 := by norm_num
  have hfactor : 0 ≤ 1 - (13 / 3) * y := by nlinarith
  have hfactorOne : 1 - (13 / 3) * y ≤ 1 := by nlinarith
  have hfourth : 0 ≤ x ^ 4 := pow_nonneg hx.le 4
  have hfifth : 0 ≤ x ^ 5 := pow_nonneg hx.le 5
  have hratioTerm :
      |(b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y)| ≤ KG * x ^ 5 := by
    rw [abs_mul, abs_of_nonneg hfactor]
    exact (mul_le_mul_of_nonneg_right hratio hfactor).trans
      (mul_le_of_le_one_right (mul_nonneg hKG hfifth) hfactorOne)
  have hscaleTerm : |(13 / 3 : ℝ) * (y - x + (3 / 2) * x ^ 4)| ≤
      (13 / 3) * Kε * x ^ 5 := by
    rw [abs_mul]
    norm_num
    calc
      (13 / 3 : ℝ) * |y - x + (3 / 2) * x ^ 4| ≤ (13 / 3) * (Kε * x ^ 5) :=
        mul_le_mul_of_nonneg_left hscale hthirteen
      _ = _ := by ring
  have hproductTerm : |(169 / 6 : ℝ) * x ^ 4 * y| ≤ (169 / 6) * x ^ 5 := by
    rw [abs_of_nonneg]
    · calc
        (169 / 6 : ℝ) * x ^ 4 * y ≤ (169 / 6) * x ^ 4 * x :=
          mul_le_mul_of_nonneg_left hyx (mul_nonneg hleading hfourth)
        _ = (169 / 6) * x ^ 5 := by ring
    · positivity
  rw [compensatedAmplitudeIdentity a b x y (ne_of_gt ha), abs_mul, abs_of_pos ha]
  have hinside :
      |(b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y) -
          (13 / 3) * (y - x + (3 / 2) * x ^ 4) + (169 / 6) * x ^ 4 * y| ≤
        (KG + (13 / 3) * Kε + 169 / 6) * x ^ 5 := by
    calc
      _ ≤ |(b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y) -
          (13 / 3) * (y - x + (3 / 2) * x ^ 4)| + |(169 / 6 : ℝ) * x ^ 4 * y| :=
        abs_add_le _ _
      _ ≤ (|(b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y)| +
          |(13 / 3 : ℝ) * (y - x + (3 / 2) * x ^ 4)|) +
          |(169 / 6 : ℝ) * x ^ 4 * y| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (KG * x ^ 5 + (13 / 3) * Kε * x ^ 5) + (169 / 6) * x ^ 5 :=
        add_le_add (add_le_add hratioTerm hscaleTerm) hproductTerm
      _ = _ := by ring
  have hboundNonneg : 0 ≤ (KG + (13 / 3) * Kε + 169 / 6) * x ^ 5 := by positivity
  calc
    a * |(b / a - 1 + (13 / 2) * x ^ 4) * (1 - (13 / 3) * y) -
        (13 / 3) * (y - x + (3 / 2) * x ^ 4) + (169 / 6) * x ^ 4 * y| ≤
        a * ((KG + (13 / 3) * Kε + 169 / 6) * x ^ 5) :=
      mul_le_mul_of_nonneg_left hinside ha.le
    _ ≤ M * ((KG + (13 / 3) * Kε + 169 / 6) * x ^ 5) :=
      mul_le_mul_of_nonneg_right haM hboundNonneg
    _ = _ := by ring

/-- summing the source compensated
increments gives the full quadratic amplitude remainder with coefficient `13/3`.
The hypotheses are scalar recurrence residuals and uniform bounds, not the desired tail estimate. -/

theorem amplitudeQuadraticTail (a ε : ℕ → ℝ) (A M KG Kε : ℝ)
    (ha : ∀ n, 0 < a n) (haM : ∀ n, a n ≤ M)
    (hε : ∀ n, 0 < ε n) (hsmall : ∀ n, (13 / 3) * ε n ≤ 1 / 2)
    (hdecrement : ∀ n, ε n ^ 4 ≤ ε n - ε (n + 1))
    (hKG : 0 ≤ KG) (hKε : 0 ≤ Kε)
    (hratio : ∀ n, |a (n + 1) / a n - 1 + (13 / 2) * ε n ^ 4| ≤ KG * ε n ^ 5)
    (hscale : ∀ n, |ε (n + 1) - ε n + (3 / 2) * ε n ^ 4| ≤ Kε * ε n ^ 5)
    (hlimit : Tendsto a atTop (𝓝 A)) (hεzero : Tendsto ε atTop (𝓝 0))
    (hAnonneg : 0 ≤ A) (hAM : A ≤ M) (j : ℕ) :
    |a j - A - (13 / 3) * A * ε j| ≤
      2 * (M * (KG + (13 / 3) * Kε + 169 / 6) + (169 / 9) * M) * ε j ^ 2 := by
  let b : ℕ → ℝ := fun n ↦ a n * (1 - (13 / 3) * ε n)
  let L : ℝ := M * (KG + (13 / 3) * Kε + 169 / 6)
  have hM : 0 ≤ M := (ha 0).le.trans (haM 0)
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  have hfourFive : 3 + 1 ≤ 5 := by norm_num
  have htail : ∀ n : ℕ, Summable (fun k : ℕ ↦ ε (n + k) ^ 5) ∧
      (∑' k : ℕ, ε (n + k) ^ 5) ≤ 1 * ε n ^ 2 := by
    intro n
    have hpositive : ∀ (_ : Unit) k, 0 < ε k := fun _ k ↦ hε k
    have hdecrease : ∀ (_ : Unit) k, (1 : ℝ) * ε k ^ (3 + 1) ≤ ε k - ε (k + 1) := by
      intro _ k
      simpa using hdecrement k
    have hraw := ParabolicRecurrence.summable_tail_pow_and_tsum_le_of_decrement
      (ε := fun _ : Unit ↦ ε) (p := 3) (q := 5) zero_lt_one hfourFive
      hpositive hdecrease () n
    simpa using hraw
  have hbound : ∀ n, ‖b (n + 1) - b n‖ ≤ L * ε n ^ 5 := by
    intro n
    have hyx : ε (n + 1) ≤ ε n := by
      have hnonneg : 0 ≤ ε n ^ 4 := pow_nonneg (hε n).le 4
      linarith [hdecrement n]
    simpa only [Real.norm_eq_abs, b, L] using
      compensatedAmplitudeIncrement (a n) (a (n + 1)) (ε n) (ε (n + 1)) M KG Kε
        (ha n) (haM n) (hε n) (hε (n + 1)).le hyx (hsmall n) hKG hKε
        (hratio n) (hscale n)
  have hsumPower : Summable (fun n ↦ ε n ^ 5) := by
    simpa using (htail 0).1
  have hsumNorm : Summable (fun n ↦ ‖b (n + 1) - b n‖) :=
    (hsumPower.mul_left L).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hbLimit : Tendsto b atTop (𝓝 A) := by
    have hconstant : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hfactor : Tendsto (fun n ↦ 1 - (13 / 3) * ε n) atTop (𝓝 1) := by
      simpa using hconstant.sub (hεzero.const_mul (13 / 3 : ℝ))
    simpa only [b, mul_one] using hlimit.mul hfactor
  have hbError : |b j - A| ≤ L * ε j ^ 2 := by
    simpa only [Real.norm_eq_abs, mul_one] using
      SequenceTail.norm_sub_limit_le hL hsumNorm hbLimit hbound htail j
  have hidentity : (1 - (13 / 3) * ε j) * (a j - A - (13 / 3) * A * ε j) =
      b j - A + (169 / 9) * A * ε j ^ 2 := by
    dsimp only [b]
    ring
  have hfactorHalf : 1 / 2 ≤ 1 - (13 / 3) * ε j := by linarith [hsmall j]
  have hfactorNonneg : 0 ≤ 1 - (13 / 3) * ε j := by linarith
  have hcorrection : |(169 / 9 : ℝ) * A * ε j ^ 2| ≤ (169 / 9) * M * ε j ^ 2 := by
    rw [abs_of_nonneg]
    · have hcoefficient : (0 : ℝ) ≤ 169 / 9 := by norm_num
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAM hcoefficient) (sq_nonneg _)
    · positivity
  have hproductBound : (1 - (13 / 3) * ε j) * |a j - A - (13 / 3) * A * ε j| ≤
      (L + (169 / 9) * M) * ε j ^ 2 := by
    calc
      _ = |(1 - (13 / 3) * ε j) * (a j - A - (13 / 3) * A * ε j)| := by
        rw [abs_mul, abs_of_nonneg hfactorNonneg]
      _ = |b j - A + (169 / 9) * A * ε j ^ 2| := congrArg abs hidentity
      _ ≤ |b j - A| + |(169 / 9 : ℝ) * A * ε j ^ 2| := abs_add_le _ _
      _ ≤ L * ε j ^ 2 + (169 / 9) * M * ε j ^ 2 := add_le_add hbError hcorrection
      _ = _ := by ring
  have hhalf : (1 / 2) * |a j - A - (13 / 3) * A * ε j| ≤
      (1 - (13 / 3) * ε j) * |a j - A - (13 / 3) * A * ε j| :=
    mul_le_mul_of_nonneg_right hfactorHalf (abs_nonneg _)
  dsimp only [L] at hproductBound
  linarith

/-- the ORIGINAL two-step map has a C⁷
invariant tangent graph, constructed by uniform C⁸ ZERO-START graph-transform
iterates and Arzelà–Ascoli. No earlier fixed-section regularity theorem is used. -/

theorem existsInvariantCenterGraph :
    ∃ p h : ℝ → ℝ,
      ContDiffAt ℝ 7 (fun ε ↦ (p ε, h ε)) 0 ∧ (p 0, h 0) = (2, 1) ∧
      HasFDerivAt (fun ε ↦ (p ε, h ε)) (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0 ∧
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let nextScale := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (nextScale, p nextScale, h nextScale)) := by
  obtain ⟨d, hν, _, _, _, _, _, hR, hgerm, hbunching⟩ := sourceCutoffData
  have hνEight : 8 ≤ d.nu := by rw [hν]
  have honeTwo : 1 ≤ 2 := by norm_num
  have htop : ∀ r : ℕ, 2 ≤ r → r ≤ 8 →
      ((d.linearRate : ℝ) + (d.epsilon : ℝ) * (1 + (d.slope : ℝ))) *
        (d.lower : ℝ)⁻¹ ^ r < 1 := by
    intro r hrTwo hrEight
    exact hbunching r (honeTwo.trans hrTwo) hrEight
  let ζ := LocalInvariantGraph.GraphIterateBounds.graphLimit d
  have hfixed : d.transform ζ = ζ :=
    LocalInvariantGraph.GraphIterateBounds.graphLimit_fixed d
  have hsmooth : ContDiffAt ℝ 7 (ζ : ℝ → ℝ × ℝ) 0 :=
    (LocalInvariantGraph.GraphIterateBounds.graphLimit_contDiff_seven d hνEight htop).contDiffAt
  exact invariantGraphOfSmoothFixedGraph d hR hgerm ζ hfixed hsmooth

end ReasLib.Optimization.DFP.CenterManifold
