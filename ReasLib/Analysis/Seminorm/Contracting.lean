/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Contraction relative to a seminorm

A seminorm contracts an endomorphism below a threshold `r` if the pullback
seminorm is dominated by `c • p` for some nonnegative `c < r`. Equivalently,
the same coefficient bounds `p (L x)` by `c * p x` for every vector `x`.
-/

public section

universe u v

namespace Seminorm

variable {𝕜 : Type u} {E : Type v} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A seminorm contracts an endomorphism below `r` when it admits a uniform coefficient
strictly smaller than `r`. -/
def IsContracting (p : Seminorm 𝕜 E) (L : Module.End 𝕜 E) (r : NNReal) : Prop :=
  ∃ c : NNReal, c < r ∧ p.comp L ≤ c • p

/-- Contraction of a seminorm expressed as a pointwise estimate. -/
theorem isContracting_iff {p : Seminorm 𝕜 E} {L : Module.End 𝕜 E} {r : NNReal} :
    p.IsContracting L r ↔
      ∃ c : NNReal, c < r ∧ ∀ x, p (L x) ≤ (c : ℝ) * p x := by
  -- Evaluate the seminorm-order bound pointwise and normalize the scalar action.
  simp only [IsContracting, le_def, comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul]

end Seminorm
