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

/-- An initialized sequence has the prescribed zeroth term. -/
public theorem Optimization.IsInitialized.init_eq {α : Type u} {x₀ : α} {x : Nat → α}
    (h : Optimization.IsInitialized x₀ x) : x 0 = x₀ :=
  h

/-- Initialization is exactly the condition on the zeroth term. -/
public theorem Optimization.isInitialized_iff {α : Type u} {x₀ : α} {x : Nat → α} :
    Optimization.IsInitialized x₀ x ↔ x 0 = x₀ :=
  Iff.rfl
