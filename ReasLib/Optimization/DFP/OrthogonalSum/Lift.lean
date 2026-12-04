/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum
public import ReasLib.Optimization.DFP.Orbit
public import ReasLib.Optimization.DFP.OrthogonalSum.Transport

public section

/-!
# Orthogonal-sum transport for DFP orbits

The inverse-form DFP recurrence is preserved by adjoining an orthogonal quadratic block.
-/

universe u v

open scoped Matrix

namespace DFP.IsOrbit

/-- A certified DFP orbit lifts to the objective extended by a quadratic on the right
summand. Step lengths stay the same, points and gradients embed into the left summand,
and inverse Hessians extend by an identity block. -/
theorem orthogonalSum_inl {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ ι} {H : ℕ → Matrix ι ι ℝ}
    (h : DFP.IsOrbit f α x g H) :
    DFP.IsOrbit (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f) α
      (fun k ↦ EuclideanSpace.OrthogonalSum.inl (κ := κ) (x k))
      (fun k ↦ EuclideanSpace.OrthogonalSum.inl (κ := κ) (g k))
      (fun k ↦ EuclideanSpace.OrthogonalSum.extendMatrix (κ := κ) (H k)) := by
  refine {
    stepLengthPos := h.stepLengthPos
    gradientAt := fun k =>
      EuclideanSpace.OrthogonalSum.Gradient.hasGradientAt_objective_inl (h.gradientAt k)
    pointSucc := ?_
    inverseHessianSucc := ?_
  }
  · intro k
    rw [DFP.steps_apply,
      DFP.OrthogonalSum.Transport.directions_inl (κ := κ) H g k]
    rw [← (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).map_smul,
      ← (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).map_add]
    have hp := congrArg (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ))
      (h.pointSucc k)
    rw [DFP.steps_apply] at hp
    exact hp
  · intro k
    rw [DFP.steps_apply,
      DFP.OrthogonalSum.Transport.directions_inl (κ := κ) H g k,
      ← (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).map_smul,
      ← DFP.steps_apply α (DFP.directions H g) k,
      DFP.gradientChanges_apply,
      ← (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).map_sub,
      ← DFP.gradientChanges_apply g k,
      DFP.OrthogonalSum.Transport.inverseDFPUpdate_extendMatrix_inl]
    exact congrArg (EuclideanSpace.OrthogonalSum.extendMatrix (κ := κ))
      (h.inverseHessianSucc k)

end DFP.IsOrbit
