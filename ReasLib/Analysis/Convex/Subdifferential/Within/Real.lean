/-
Copyright (c) 2023 Wanyi He, Chenyi Li, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li, Zichen Wang
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual

@[expose] public section

/-- On the whole space the within support set is the existing real-valued continuous-dual view. -/
theorem subdifferentialWithinAt_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : subdifferentialWithinAt f Set.univ x = subdifferentialAt f x := by
  ext g
  rw [mem_subdifferentialWithinAt]
  change _ ↔ is_subgradient_at (fun y ↦ (f y : EReal)) x (g : Module.Dual ℝ E)
  rw [is_subgradient_at_coe_iff]
  simp
