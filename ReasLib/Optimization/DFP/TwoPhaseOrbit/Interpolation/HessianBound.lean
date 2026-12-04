/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.Interpolation.UniformBounds
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.Interpolation.SmoothExtension
import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointIsolation.ShrinkingSupport
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumWeightedBounds
import ReasLib.Analysis.Calculus.Gradient.HessianNorm

/-!
# Global Hessian bound for the interpolation correction

The endpoint bump correction of an invariant slow-curve orbit has Hessian
norm at most `K * ε₀` everywhere in the plane. A single constant `K`
works for all sufficiently small positive initial scales `ε₀` for which
the orbit centers converge and the amplitudes converge to a positive limit.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

/-- Under the invariant state-map and fifth-order jet hypotheses, the Hessian of the
global bump correction is bounded by a constant times the initial scale for all
sufficiently small slow-curve orbits. -/
theorem slowCurveBumpCorrectionHessianBound (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5)) :
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∃ K > 0,
      ∀ ε₀ ∈ Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
                Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                ∀ z : EuclideanSpace ℝ (Fin 2),
                  ‖EuclideanPlane.hessian (orbit.bumpCorrection Clim Glim) z‖ ≤ K * ε₀ := by
  let curve := DFP.TwoLeg.SlowCurve.ofAsymptotics
    p h h_pJet h_hJet h_invariant
  obtain ⟨εbar, hεbar, K, hK, hBound⟩ :=
    curve.bumpCorrectionHessianBound
  refine ⟨εbar, hεbar, K, hK, ?_⟩
  intro ε₀ hε₀
  simpa only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
    DFP.TwoLeg.SlowCurve.ofAsymptotics_high] using hBound ε₀ hε₀
