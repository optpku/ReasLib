/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization under Apache 2.0.
Source: lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/WeaklySingularIntegral.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inverse square root

This function gives both the singular kernel of order one half and the
radius associated to the precision of a canonical neighborhood.
-/

@[expose] public section

namespace Real

/-- The reciprocal square root. At nonpositive arguments the value is zero. -/
noncomputable def invSqrt (r : ℝ) : ℝ := (Real.sqrt r)⁻¹

theorem invSqrt_nonneg (r : ℝ) : 0 ≤ invSqrt r :=
  inv_nonneg.mpr (Real.sqrt_nonneg r)

/-- On the nonnegative half-line the kernel is a real power. -/
theorem invSqrt_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    invSqrt r = r ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hr, ← Real.sqrt_eq_rpow]
  rfl

/-- On positive arguments a larger input gives a smaller reciprocal square root. -/
theorem invSqrt_anti {delta eps : ℝ} (hd : 0 < delta) (hde : delta ≤ eps) :
    invSqrt eps ≤ invSqrt delta :=
  inv_anti₀ (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt hde)

end Real
