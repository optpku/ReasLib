/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Continuity of the absolute principal angle

For a real angle modulo `2π`, the absolute value of its principal
representative is `Real.arccos` of its cosine. This identity proves that
`θ ↦ |θ.toReal|` is continuous on the entire angle space, including at the
branch cut.
-/

public section

namespace Real.Angle

/-- Although the principal representative `Angle.toReal` jumps at the branch cut,
its absolute value is a globally continuous function of the angle. -/
@[continuity, fun_prop]
theorem continuous_abs_toReal : Continuous (fun θ : Angle ↦ |θ.toReal|) := by
  have hformula : (fun θ : Angle ↦ |θ.toReal|) =
      fun θ ↦ Real.arccos (Real.Angle.cos θ) := by
    funext θ
    rw [← Real.Angle.cos_toReal, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg θ.toReal) (Real.Angle.abs_toReal_le_pi θ)]
  rw [hformula]
  exact Real.continuous_arccos.comp Real.Angle.continuous_cos

end Real.Angle
