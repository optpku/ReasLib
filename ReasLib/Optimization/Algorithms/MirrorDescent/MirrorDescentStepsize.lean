/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Real.Sqrt
public import ReasLib.Analysis.Optimization.MirrorDescentStepsize

@[expose] public section

section

noncomputable section

universe u

section

/- The predefined diminishing mirror-descent stepsize family
`t_k = √(2σ) / (L_f √(k + 1))`. -/
end

section

variable {E : Type u} [NormedAddCommGroup E]

/- The adaptive mirror-descent stepsize family uses the fallback bound `L_f` when
`‖g k‖ = 0` and otherwise uses the realized norm `‖g k‖`. -/
end

end
