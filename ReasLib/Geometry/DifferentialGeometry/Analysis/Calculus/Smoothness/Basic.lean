/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Differentiability of smooth functions on open sets -/

open Set
open scoped ContDiff

namespace DifferentialGeometry

/-- The smoothness order `∞` satisfies the nonzero order condition for differentiability. -/
lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

namespace Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma differentiableAt_of_contDiffOn_isOpen {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) {y : X} (hy : y ∈ V) : DifferentiableAt ℝ u y := by
  have hdo : DifferentiableOn ℝ u V := hu.differentiableOn infty_ne_zero
  exact (hdo y hy).differentiableAt (hV.mem_nhds hy)

end Analysis
end DifferentialGeometry
