/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrability of linear combinations

Real-valued integrable functions are closed under pointwise real linear
combinations. The result follows by scaling each function and adding the
two integrable terms.
-/

@[expose] public section

namespace MeasureTheory

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}

/-- If two real-valued functions are integrable, then every pointwise real linear combination
`a • f + b • g` is integrable. -/
theorem integrable_linear_combination {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) : Integrable (a • f + b • g) μ := by
  exact (hf.smul a).add (hg.smul b)

end MeasureTheory
