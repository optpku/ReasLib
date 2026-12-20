/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module

/-!
# Telescoping of the two-leg center displacement

For two planar legs with an orthogonal intermediate frame `F`, the center
displacement is the sum of the two step displacements minus the net gradient
increment, all expressed in the initial frame. If the gradient increments are
`A₀ s₀` and `A₁ s₁` in the respective frames, telescoping expresses the center
displacement as `(s₀ - A₀ s₀) + F (s₁ - A₁ s₁)`. In particular it vanishes
under identity controls.
-/

public section

noncomputable section

open scoped Matrix

namespace DFP.TwoLeg.Mixed

/-- The planar two-leg center displacement vanishes when each identity-control gradient
increment equals its leg displacement and the intermediate frame is orthogonal. The second
gradient and displacement are transported back to the initial frame by `F`. -/
theorem centerDisplacement_zero_of_identityGradientIncrements
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ g₁ g₂ s₀ s₁ : Fin 2 → ℝ)
    (horth : F * F.transpose = 1)
    (hfirst : g₁ = g₀ + s₀)
    (hsecond : g₂ = F.transpose *ᵥ g₁ + s₁) :
    WithLp.toLp 2 s₀ + WithLp.toLp 2 (F *ᵥ s₁) -
        (WithLp.toLp 2 (F *ᵥ g₂) - WithLp.toLp 2 g₀) = 0 := by
  have htransport : F *ᵥ g₂ = g₀ + s₀ + F *ᵥ s₁ := by
    rw [hsecond, hfirst, Matrix.mulVec_add, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec]
  rw [htransport]
  simp only [WithLp.toLp_add]
  module

/-- With an orthogonal intermediate frame, the two-leg center displacement is the sum of
the first control defect and the second control defect transported by `F`. -/
theorem centerDisplacement_eq_controlDefects
    (F A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ g₁ g₂ s₀ s₁ : Fin 2 → ℝ)
    (horth : F * F.transpose = 1)
    (hfirst : g₁ = g₀ + A₀ *ᵥ s₀)
    (hsecond : g₂ = F.transpose *ᵥ g₁ + A₁ *ᵥ s₁) :
    WithLp.toLp 2 s₀ + WithLp.toLp 2 (F *ᵥ s₁) -
        (WithLp.toLp 2 (F *ᵥ g₂) - WithLp.toLp 2 g₀) =
      WithLp.toLp 2 (s₀ - A₀ *ᵥ s₀) +
        WithLp.toLp 2 (F *ᵥ (s₁ - A₁ *ᵥ s₁)) := by
  have htransport : F *ᵥ g₂ =
      g₀ + A₀ *ᵥ s₀ + F *ᵥ (A₁ *ᵥ s₁) := by
    rw [hsecond, hfirst, Matrix.mulVec_add, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec]
  rw [htransport]
  simp only [WithLp.toLp_add, WithLp.toLp_sub, Matrix.mulVec_sub]
  module

end DFP.TwoLeg.Mixed
