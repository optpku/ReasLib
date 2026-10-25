/-
Copyright (c) 2023 Wanyi He, Chenyi Li, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li, Zichen Wang
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import Mathlib.Analysis.Normed.Module.Dual

@[expose] public section

/-- Continuous linear supports on a set. The base point need not belong to the set. -/
@[expose] def subdifferentialWithinAt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {g | ∀ y∈s, f x+g (y-x)≤f y}

@[simp]
theorem mem_subdifferentialWithinAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} {g : StrongDual ℝ E} :
    g ∈ subdifferentialWithinAt f s x ↔ ∀ y∈s, f x+g (y-x)≤f y := Iff.rfl
