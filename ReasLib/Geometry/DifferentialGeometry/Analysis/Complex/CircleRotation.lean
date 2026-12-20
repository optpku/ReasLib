/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

theorem rotation_exp_circleMap (α θ : ℝ) :
    rotation (Circle.exp α) (circleMap 0 1 θ) = circleMap 0 1 (α + θ) := by
  simp [rotation_apply, Circle.coe_exp, circleMap, Complex.exp_add, add_mul]
