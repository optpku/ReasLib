/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Tactic.Linarith

/-!
# Great-circle distance on a sphere

On the unit sphere in three-dimensional Euclidean space, `greatCircleDist`
is the arccosine of the inner product. It equals the unoriented angle between
the radius vectors, so the triangle inequality for angles gives the triangle
inequality for this distance. The file also proves nonnegativity, symmetry,
and vanishing on the diagonal.

`greatCircleDistOfRadius` gives the radius-scaled formula, dividing the inner
product by the squared radius before taking the arccosine.
-/

open scoped RealInnerProductSpace

@[expose] public section

/-- The great-circle distance on the unit sphere in three-dimensional Euclidean space
is the arccosine of the real inner product. -/
noncomputable def greatCircleDist
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.arccos (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))

/-- The great-circle distance of unit vectors equals their unoriented angle. -/
lemma greatCircleDist_eq_angle (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    greatCircleDist x y =
      InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin 3))
        (y : EuclideanSpace ℝ (Fin 3)) := by
  have hx := norm_eq_of_mem_sphere x
  have hy := norm_eq_of_mem_sphere y
  simp [greatCircleDist, InnerProductGeometry.angle, hx, hy]

/-- The great-circle distance on the unit sphere satisfies the triangle inequality. -/
lemma greatCircleDist_triangle (x y z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    greatCircleDist x z ≤ greatCircleDist x y + greatCircleDist y z := by
  have h :=
    InnerProductGeometry.angle_le_angle_add_angle
      (x : EuclideanSpace ℝ (Fin 3))
      (y : EuclideanSpace ℝ (Fin 3))
      (z : EuclideanSpace ℝ (Fin 3))
  simpa [greatCircleDist_eq_angle] using h

/-- The great-circle distance on the unit sphere is nonnegative, vanishes on the
diagonal, is symmetric, and satisfies the triangle inequality. -/
lemma greatCircleDist_metric_axioms :
    (∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 ≤ greatCircleDist x y) ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, greatCircleDist x x = 0) ∧
      (∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, greatCircleDist x y = greatCircleDist y x) ∧
      (∀ x y z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, greatCircleDist x z ≤
        greatCircleDist x y + greatCircleDist y z) := by
  refine ⟨?nonneg, ?diag, ?symm, ?triangle⟩
  · intro x y
    have h := Real.arccos_nonneg (inner (𝕜 := ℝ)
      (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))
    simpa [greatCircleDist] using h
  · intro x
    have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
    have hinner :
        inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
          (x : EuclideanSpace ℝ (Fin 3)) = 1 := by
      have h := real_inner_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin 3))
      nlinarith [h, hxnorm]
    calc
      greatCircleDist x x
          = Real.arccos
              (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
                (x : EuclideanSpace ℝ (Fin 3))) := rfl
      _ = Real.arccos 1 := by rw [hinner]
      _ = 0 := Real.arccos_one
  · intro x y
    simp [greatCircleDist, real_inner_comm]
  · intro x y z
    -- The triangle inequality for the great circle distance is nontrivial.
    simpa using greatCircleDist_triangle x y z

/-- The radius-scaled great-circle formula on a sphere of radius r is
r * arccos (⟪x, y⟫ / r²), with real division defined for every radius. -/
noncomputable def greatCircleDistOfRadius (r : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r) : ℝ :=
  r * Real.arccos
    (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) / (r ^ 2))

end
