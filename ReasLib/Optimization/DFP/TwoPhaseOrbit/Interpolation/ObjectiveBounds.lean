/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.RealizedObjective
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.Interpolation.SmoothExtension
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.Interpolation.HessianBound
public import ReasLib.Analysis.Calculus.EuclideanPlaneHessian
public import Mathlib.Analysis.Convex.Strong
import ReasLib.Analysis.Convex.EuclideanPlaneHessian
import ReasLib.Analysis.Convex.HessianPerturbation.Bounds

/-!
# Regularity and convexity of the realized objective

The objective obtained by adding the endpoint bump correction to the
quadratic centered at the limiting center is globally `C²`. The Hessian of
the correction is uniformly small at sufficiently small initial scales,
which bounds the objective Hessian between `(1/2) I` and `(3/2) I` in the
positive semidefinite order. The lower bound gives global strong convexity
with constant `1/2`.
-/

public section

noncomputable section

open Filter Set
open scoped Asymptotics Matrix Topology

/-- For a slow curve invariant near zero under the DFP state map and satisfying the
specified fifth-order jet remainder estimates, the realized objective is globally twice
continuously differentiable at all sufficiently small positive initial scales for which
the orbit centers converge and the amplitudes converge to a positive limit. -/
theorem contDiff_two_slowCurveRealizedObjective (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε ↦ ε ^ 5)) :
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
      ∀ Clim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
          ∀ Glim > 0,
            Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
              ContDiff ℝ 2 (orbit.realizedObjective Clim Glim) := by
  obtain ⟨εbar, hεbar, hBump⟩ :=
    contDiff_two_slowCurveBumpCorrection
      p h h_invariant h_pJet h_hJet
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
  intro Clim hClim Glim hGlim hGlimTendsto
  have hBumpData := hBump ε₀ hε₀ Clim hClim
    Glim hGlim hGlimTendsto
  have hObjective : orbit.realizedObjective Clim Glim = fun z ↦
      (1 / 2 : ℝ) * ‖z - Clim‖ ^ 2 + orbit.bumpCorrection Clim Glim z := by
    funext z
    exact DFP.TwoPhaseOrbit.realizedObjective_apply orbit Clim Glim z
  rw [hObjective]
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact HessianPerturbation.contDiffAt_halfNormSq_sub_add
    Clim (orbit.bumpCorrection Clim Glim) z hBumpData.contDiffAt

/-- For a slow curve invariant near zero under the DFP state map and satisfying the
specified fifth-order jet remainder estimates, there is a constant `K > 0` such that at
every sufficiently small positive initial scale `ε₀` with `K * ε₀ ≤ 1 / 2`, the Hessian
matrix of the realized objective lies globally between `(1 / 2)I` and `(3 / 2)I` in the
positive semidefinite order, provided the orbit centers converge and the amplitudes
converge to a positive limit. -/
theorem slowCurveRealizedObjectiveHessianBounds (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε ↦ ε ^ 5)) :
    ∃ εbar ∈ Ioo (0 : ℝ) (1 / 4), ∃ K > 0,
      ∀ ε₀ ∈ Ioc 0 εbar, K * ε₀ ≤ 1 / 2 →
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
              Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                ∀ z : EuclideanSpace ℝ (Fin 2),
                  (EuclideanPlane.hessianMatrix (orbit.realizedObjective Clim Glim) z -
                    (1 / 2 : ℝ) • 1).PosSemidef ∧
                  ((3 / 2 : ℝ) • 1 -
                    EuclideanPlane.hessianMatrix
                      (orbit.realizedObjective Clim Glim) z).PosSemidef := by
  obtain ⟨ηBump, hηBump, hBump⟩ :=
    contDiff_two_slowCurveBumpCorrection
      p h h_invariant h_pJet h_hJet
  obtain ⟨ηHessian, hηHessian, K, hK, hHessian⟩ :=
    slowCurveBumpCorrectionHessianBound
      p h h_invariant h_pJet h_hJet
  let εbar := min ηBump ηHessian
  have hεbarPos : 0 < εbar := by
    dsimp only [εbar]
    exact lt_min hηBump.1 hηHessian.1
  have hεbarLt : εbar < (1 / 4 : ℝ) :=
    (min_le_left _ _).trans_lt hηBump.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, K, hK, ?_⟩
  intro ε₀ hε₀ hSmall
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
  have hεBump : ε₀ ∈ Ioc 0 ηBump :=
    ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεHessian : ε₀ ∈ Ioc 0 ηHessian :=
    ⟨hε₀.1, hε₀.2.trans (min_le_right _ _)⟩
  intro Clim hClim Glim hGlim hGlimTendsto
  have hBumpData := hBump ε₀ hεBump Clim hClim
    Glim hGlim hGlimTendsto
  have hHessianData := hHessian ε₀ hεHessian Clim hClim
    Glim hGlim hGlimTendsto
  intro z
  have hNormHalf :
      ‖EuclideanPlane.hessian (orbit.bumpCorrection Clim Glim) z‖ ≤ 1 / 2 :=
    (hHessianData z).trans hSmall
  have hBounds := EuclideanPlane.hessianMatrix_sqNorm_add_bounds_of_norm_le
    Clim (orbit.bumpCorrection Clim Glim) z (1 / 2 : ℝ)
      hBumpData.contDiffAt hNormHalf
  have hObjective : orbit.realizedObjective Clim Glim = fun x ↦
      (1 / 2 : ℝ) * ‖x - Clim‖ ^ 2 + orbit.bumpCorrection Clim Glim x := by
    funext x
    exact DFP.TwoPhaseOrbit.realizedObjective_apply orbit Clim Glim x
  rw [hObjective]
  norm_num at hBounds
  exact hBounds

namespace DFP.TwoPhaseOrbit

/-- For a slow curve invariant near zero under the DFP state map and satisfying the
specified fifth-order jet remainder estimates, there is a constant `K > 0` such that
at every sufficiently small positive initial scale `ε₀` with `K * ε₀ ≤ 1 / 2`,
if the orbit centers converge and the amplitudes converge to a positive limit,
the realized objective is globally `(1 / 2)`-strongly convex and hence uniformly
convex with quadratic modulus `fun r ↦ (1 / 2 : ℝ) / 2 * r ^ 2`. -/
theorem slowCurveRealizedObjective_strongConvexOn (p h : ℝ → ℝ)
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
      ∀ ε₀ ∈ Ioc 0 εbar, K * ε₀ ≤ 1 / 2 →
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
        ∀ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
            ∀ Glim > 0,
              Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
                StrongConvexOn Set.univ (1 / 2) (orbit.realizedObjective Clim Glim) := by
  obtain ⟨ηSmooth, hηSmooth, hSmooth⟩ :=
    contDiff_two_slowCurveRealizedObjective
      p h h_invariant h_pJet h_hJet
  obtain ⟨ηBounds, hηBounds, K, hK, hBounds⟩ :=
    slowCurveRealizedObjectiveHessianBounds
      p h h_invariant h_pJet h_hJet
  let εbar := min ηSmooth ηBounds
  have hεbarPos : 0 < εbar := by
    dsimp only [εbar]
    exact lt_min hηSmooth.1 hηBounds.1
  have hεbarLt : εbar < (1 / 4 : ℝ) :=
    (min_le_left _ _).trans_lt hηSmooth.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, K, hK, ?_⟩
  intro ε₀ hε₀ hSmall
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
  have hεSmooth : ε₀ ∈ Ioc 0 ηSmooth :=
    ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεBounds : ε₀ ∈ Ioc 0 ηBounds :=
    ⟨hε₀.1, hε₀.2.trans (min_le_right _ _)⟩
  intro Clim hClim Glim hGlim hGlimTendsto
  have hSmoothData := hSmooth ε₀ hεSmooth Clim hClim
    Glim hGlim hGlimTendsto
  have hBoundsData := hBounds ε₀ hεBounds hSmall Clim hClim
    Glim hGlim hGlimTendsto
  have hHalfPos : (0 : ℝ) < 1 / 2 := by
    norm_num
  refine EuclideanPlane.strongConvexOn_of_hessian_lower_bound
    (orbit.realizedObjective Clim Glim) (1 / 2 : ℝ)
      hSmoothData hHalfPos ?_
  intro x v
  have hLower := (EuclideanPlane.lowerBound_hessianMatrix_iff
    (orbit.realizedObjective Clim Glim) x (1 / 2 : ℝ)
      hSmoothData.contDiffAt).mp (hBoundsData x).1
  exact hLower v

end DFP.TwoPhaseOrbit
