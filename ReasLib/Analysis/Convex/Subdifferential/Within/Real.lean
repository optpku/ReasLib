/-
Copyright (c) 2023 Wanyi He, Chenyi Li, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.StrongDualSubdifferential

/-!
# Whole-space specialization of the within subdifferential

For a real-valued function on a real normed space, testing the affine support
inequality on the whole space gives the same continuous-dual set as
`subdifferentialAt`. The equality connects the within-set definition to the
subgradient predicate for the function coerced to extended reals.
-/

@[expose] public section

/-- On the whole space the within support set is the existing real-valued continuous-dual view. -/
theorem subdifferentialWithinAt_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : subdifferentialWithinAt f Set.univ x = subdifferentialAt f x := by
  ext g
  rw [mem_subdifferentialWithinAt]
  change _ ↔ is_subgradient_at (fun y ↦ (f y : EReal)) x (g : Module.Dual ℝ E)
  rw [is_subgradient_at_coe_iff]
  simp
