/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Optimization.DFP.Polar.General.Realization
public import ReasLib.Optimization.DFP.Polar.General.Transport
public import ReasLib.Optimization.DFP.LevelSetGlobalConvergence

/-!
# Certificate assembly for planar polar DFP

A feasible realized planar orbit yields a strong Wolfe counterexample with exact identities for its concrete sequences.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.Polar.General.PlanarCounterexample

/-- The standard certificate stores precisely the
objective, points, matrices, step lengths and gradients of the same construction. -/
structure SourceIdentity (p : Parameters) (κ : ℝ)
    (w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2) : Prop where
  /-- The exact explicit cutoff objective. -/
  objective : w.iteration.objective = p.objective κ
  /-- The exact polar point sequence. -/
  point : w.iteration.point = p.point
  /-- The exact positive step lengths. -/
  stepLength : w.iteration.stepLength = p.stepLength
  /-- The exact physical inverse Hessian sequence. -/
  inverseHessian : w.iteration.inverseHessian = p.inverseHessian
  /-- The canonical gradients equal the prescribed polar gradient sequence. -/
  gradients : DFP.gradients w.iteration.objective w.iteration.point = p.gradients

/-- Equality of iterations transfers the objective, points, step lengths, inverse Hessians
and gradients to the strong-Wolfe certificate. -/
def SourceIdentity.ofIterationEq {p : Parameters} {κ : ℝ}
    {w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2}
    {it : DFP.InverseIteration (Fin 2)} (hw : w.iteration = it)
    (hobjective : it.objective = p.objective κ) (hpoint : it.point = p.point)
    (hstepLength : it.stepLength = p.stepLength) (hmatrix : it.inverseHessian = p.inverseHessian)
    (hgradients : DFP.gradients it.objective it.point = p.gradients) :
    SourceIdentity p κ w := by
  constructor
  · exact (congrArg DFP.InverseIteration.objective hw).trans hobjective
  · exact congrArg DFP.InverseIteration.point hw |>.trans hpoint
  · exact congrArg DFP.InverseIteration.stepLength hw |>.trans hstepLength
  · exact congrArg DFP.InverseIteration.inverseHessian hw |>.trans hmatrix
  · simpa only [hw] using hgradients

/-- Package an actual orbit with its proved
strong Wolfe laws, Hessian bounds and gradient limit in the canonical DFP
counterexample interface, retaining every projection explicitly. -/
theorem existsSourceCertificate (p : Parameters) (κ : ℝ)
    (horbit : DFP.IsOrbit (p.objective κ) p.stepLength p.point p.gradients p.inverseHessian)
    (hpos : ∀ k, (p.inverseHessian k).PosDef)
    (hden : ∀ k,
      WithLp.ofLp (DFP.steps p.stepLength (DFP.directions p.inverseHessian p.gradients) k) ⬝ᵥ
        WithLp.ofLp (DFP.gradientChanges p.gradients k) ≠ 0)
    (hC2 : ContDiff ℝ 2 (p.objective κ))
    (hBounds : HasHessianBounds (1 / 2) (3 / 2) (p.objective κ))
    (hWolfe : ∀ k, LineSearch.IsStrongWolfe p.c1 p.c2 (p.objective κ)
      (p.point k) (p.point (k + 1) - p.point k))
    (hLimit : Tendsto (fun k ↦ ‖p.gradients k‖) atTop (𝓝 1)) :
    ∃ w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2,
      SourceIdentity p κ w ∧ w.gradientLimit = 1 := by
  let it := horbit.toInverseIteration hpos hden
  have hobjective : it.objective = p.objective κ := horbit.toInverseIteration_objective hpos hden
  have hpoint : it.point = p.point := horbit.toInverseIteration_point_eq hpos hden
  have hstepLength : it.stepLength = p.stepLength := horbit.toInverseIteration_stepLength hpos hden
  have hmatrix : it.inverseHessian = p.inverseHessian :=
    horbit.toInverseIteration_inverseHessian_eq hpos hden
  have hgradients : DFP.gradients it.objective it.point = p.gradients := by
    rw [hobjective, hpoint]
    exact horbit.gradients_eq
  have hStep (k : ℕ) : 0 < it.stepLength k := by
    rw [hstepLength]
    exact horbit.stepLengthPos k
  have hStrong (k : ℕ) : LineSearch.IsStrongWolfe p.c1 p.c2 it.objective
      (it.point k) (it.point (k + 1) - it.point k) := by
    simpa only [hobjective, hpoint] using hWolfe k
  have hWeak (k : ℕ) : LineSearch.IsWeakWolfe p.c1 p.c2 it.objective
      (it.point k) (it.point (k + 1) - it.point k) := by
    apply (hStrong k).toWeakWolfe
    simpa only [DFP.gradients_apply] using (it.gradientInnerDisplacementNeg k (hStep k)).le
  have hContDiff : ContDiff ℝ 2 it.objective := by
    rwa [hobjective]
  have hHessian : HasHessianBounds (1 / 2) (3 / 2) it.objective := by
    rwa [hobjective]
  have hTendsto : Tendsto (fun k ↦ ‖DFP.gradients it.objective it.point k‖) atTop (𝓝 1) := by
    simpa only [hgradients] using hLimit
  let weak : DFP.WolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2 := {
    iteration := it
    gradientLimit := 1
    objectiveContDiff := hContDiff
    stepLengthPos := hStep
    hessianBounds := hHessian
    weakWolfe := hWeak
    gradientLimitPos := zero_lt_one
    gradientNormTendsto := hTendsto
  }
  let w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2 := {
    toWolfeCounterexample := weak
    strongWolfe := hStrong
  }
  have hw : w.iteration = it := rfl
  have hsource := SourceIdentity.ofIterationEq hw hobjective hpoint hstepLength hmatrix hgradients
  have hgradientLimit : w.gradientLimit = 1 := rfl
  exact ⟨w, hsource, hgradientLimit⟩


/-- The canonical certificate's
secant-residual ratio is exactly the same correction quotient. -/
theorem SourceIdentity.secantResidualRatio_eq {p : Parameters} {κ : ℝ}
    {w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) p.c1 p.c2}
    (hsource : SourceIdentity p κ w)
    (hGeometry : DFP.Polar.InterpolationSum.Geometry p.point (p.supportRadius κ) p.correction)
    (β' : ℝ) (j : ℕ) :
    DFP.Polar.OrthogonalExtension.secantResidualRatio w.iteration β' j =
      ‖p.correction (2 * j + 1)‖ / ‖p.point (2 * j + 1) - p.point (2 * j)‖ ^ (1 + β') := by
  have hresidual := HolderSharpness.gradientRemainder_objective_centers hGeometry
    (2 * j) (2 * j + 1) (p.correction_even j)
  rw [← p.objective_def κ, p.gradient_objective_center κ hGeometry,
    p.gradient_objective_center κ hGeometry] at hresidual
  rw [DFP.Polar.OrthogonalExtension.secantResidualRatio_apply, hsource.gradients,
    hsource.point, hsource.objective, hresidual]

end DFP.Polar.General.PlanarCounterexample
