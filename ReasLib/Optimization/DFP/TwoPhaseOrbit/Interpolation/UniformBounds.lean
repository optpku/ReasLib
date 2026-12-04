/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointIsolation
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
public import ReasLib.Analysis.Calculus.ContDiff.AffineCutoffBump
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointBump
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointBumpBounds

/-!
# Uniform interpolation bounds for endpoint bumps

Under the invariance and jet hypotheses for a slow curve, each endpoint
bump and its first two Fréchet derivatives satisfy uniform bounds on the
bump's topological support. With cycle scale `ε` and endpoint radius `r`,
the bounds are constant multiples of `ε * r ^ 2`, `ε * r`, and `ε`,
respectively. Each estimate holds at every endpoint for all sufficiently
small positive initial scales under the stated center and amplitude limits.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

/-- For sufficiently small initial scales, each endpoint bump is uniformly bounded on
its support by a positive constant times the cycle scale and the square of its
endpoint radius. -/
theorem slowCurveBumpValueUniformBound (p h : ℝ → ℝ)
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
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∃ Kvalue > 0,
      ∀ ε₀ ∈ Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
              Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                ∀ k : ℕ, ∀ z : EuclideanSpace ℝ (Fin 2),
                  z ∈ tsupport (orbit.endpointBump Clim Glim k) →
                    ‖orbit.endpointBump Clim Glim k z‖ ≤
                      Kvalue * (orbit.state (k / 2)).ε *
                        orbit.endpointRadius k ^ 2 := by
  let curve := DFP.TwoLeg.SlowCurve.ofAsymptotics
    p h h_pJet h_hJet h_invariant
  obtain ⟨εbar, hεbar, Kvalue, hKvalue, Kgradient, hKgradient,
      Khessian, hKhessian, hcore⟩ :=
    DFP.TwoLeg.SlowCurve.endpointBumpUniformBounds curve
  have hcore' := hcore
  simp only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
    DFP.TwoLeg.SlowCurve.ofAsymptotics_high] at hcore'
  refine ⟨εbar, hεbar, Kvalue, hKvalue, ?_⟩
  intro ε₀ hε₀
  dsimp only
  intro Clim hClim Glim hGlim hGlimTendsto k z hz
  exact (hcore' ε₀ hε₀ Clim hClim Glim hGlim hGlimTendsto k z hz).1

/-- For sufficiently small initial scales, the first Fréchet derivative of each
endpoint bump is uniformly bounded on its support by a positive constant times the
cycle scale and its endpoint radius. -/
theorem slowCurveBumpFDerivUniformBound (p h : ℝ → ℝ)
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
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∃ Kgradient > 0,
      ∀ ε₀ ∈ Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
              Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                ∀ k : ℕ, ∀ z : EuclideanSpace ℝ (Fin 2),
                  z ∈ tsupport (orbit.endpointBump Clim Glim k) →
                    ‖fderiv ℝ (orbit.endpointBump Clim Glim k) z‖ ≤
                      Kgradient * (orbit.state (k / 2)).ε *
                        orbit.endpointRadius k := by
  let curve := DFP.TwoLeg.SlowCurve.ofAsymptotics
    p h h_pJet h_hJet h_invariant
  obtain ⟨εbar, hεbar, Kvalue, hKvalue, Kgradient, hKgradient,
      Khessian, hKhessian, hcore⟩ :=
    DFP.TwoLeg.SlowCurve.endpointBumpUniformBounds curve
  have hcore' := hcore
  simp only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
    DFP.TwoLeg.SlowCurve.ofAsymptotics_high] at hcore'
  refine ⟨εbar, hεbar, Kgradient, hKgradient, ?_⟩
  intro ε₀ hε₀
  dsimp only
  intro Clim hClim Glim hGlim hGlimTendsto k z hz
  exact (hcore' ε₀ hε₀ Clim hClim Glim hGlim hGlimTendsto k z hz).2.1

/-- For sufficiently small initial scales, the second Fréchet derivative of each
endpoint bump is uniformly bounded on its support by a positive constant times the
cycle scale. -/
theorem slowCurveBumpSecondFDerivUniformBound (p h : ℝ → ℝ)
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
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∃ Khessian > 0,
      ∀ ε₀ ∈ Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
              Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                ∀ k : ℕ, ∀ z : EuclideanSpace ℝ (Fin 2),
                  z ∈ tsupport (orbit.endpointBump Clim Glim k) →
                    ‖fderiv ℝ (fderiv ℝ (orbit.endpointBump Clim Glim k)) z‖ ≤
                      Khessian * (orbit.state (k / 2)).ε := by
  let curve := DFP.TwoLeg.SlowCurve.ofAsymptotics
    p h h_pJet h_hJet h_invariant
  obtain ⟨εbar, hεbar, Kvalue, hKvalue, Kgradient, hKgradient,
      Khessian, hKhessian, hcore⟩ :=
    DFP.TwoLeg.SlowCurve.endpointBumpUniformBounds curve
  have hcore' := hcore
  simp only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
    DFP.TwoLeg.SlowCurve.ofAsymptotics_high] at hcore'
  refine ⟨εbar, hεbar, Khessian, hKhessian, ?_⟩
  intro ε₀ hε₀
  dsimp only
  intro Clim hClim Glim hGlim hGlimTendsto k z hz
  exact (hcore' ε₀ hε₀ Clim hClim Glim hGlim hGlimTendsto k z hz).2.2
