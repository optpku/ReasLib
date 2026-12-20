/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Adjoints in real coordinates

`LinearMap.coordinateAdjoint` transports the Euclidean adjoint to a linear map
on finite real coordinate functions. Its defining identity moves the original
map from one argument of the dot product to the other. This identity implies
that the adjoint of a surjective map is injective and that taking the adjoint
twice recovers the original map.
-/

@[expose] public section

namespace LinearMap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Hilbert-space adjoint of a real linear map written in finite coordinates. -/
noncomputable def coordinateAdjoint (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  let e := WithLp.linearEquiv (2 : ENNReal) ℝ (ι → ℝ)
  let f := WithLp.linearEquiv (2 : ENNReal) ℝ (κ → ℝ)
  e.toLinearMap.comp ((adjoint (f.symm.toLinearMap.comp (A.comp e.toLinearMap))).comp
    f.symm.toLinearMap)

/-- The coordinate adjoint moves a linear map across the real dot product. -/
theorem dotProduct_coordinateAdjoint (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (u : ι → ℝ) (q : κ → ℝ) :
    dotProduct (A u) q = dotProduct u (coordinateAdjoint A q) := by
  let e := WithLp.linearEquiv (2 : ENNReal) ℝ (ι → ℝ)
  let f := WithLp.linearEquiv (2 : ENNReal) ℝ (κ → ℝ)
  let lift := f.symm.toLinearMap.comp (A.comp e.toLinearMap)
  simpa [lift, e, f, coordinateAdjoint, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    using (LinearMap.adjoint_inner_right lift (WithLp.toLp 2 u) (WithLp.toLp 2 q)).symm

/-- The coordinate adjoint of a surjective linear map is injective. -/
theorem coordinateAdjoint_injective_of_surjective
    (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (hA : Function.Surjective A) :
    Function.Injective (coordinateAdjoint A) := by
  intro y₁ y₂ hEq
  apply dotProduct_eq y₁ y₂
  intro z
  obtain ⟨x, rfl⟩ := hA z
  rw [dotProduct_comm y₁, dotProduct_comm y₂,
    dotProduct_coordinateAdjoint, dotProduct_coordinateAdjoint, hEq]

/-- Taking the coordinate adjoint twice recovers the original linear map. -/
@[simp] theorem coordinateAdjoint_coordinateAdjoint (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    coordinateAdjoint (coordinateAdjoint A) = A := by
  apply LinearMap.ext
  intro x
  apply dotProduct_eq
  intro y
  rw [dotProduct_comm (coordinateAdjoint (coordinateAdjoint A) x),
    ← dotProduct_coordinateAdjoint (coordinateAdjoint A) y x,
    dotProduct_comm (coordinateAdjoint A y), ← dotProduct_coordinateAdjoint A x y]

end LinearMap
