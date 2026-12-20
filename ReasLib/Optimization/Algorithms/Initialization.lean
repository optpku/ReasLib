/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-! # Initial values of iterative methods -/

/-- A sequence starts at the supplied initial value. -/
public abbrev Optimization.IsInitialized {α : Type u} (x₀ : α) (x : Nat → α) : Prop :=
  x 0 = x₀
