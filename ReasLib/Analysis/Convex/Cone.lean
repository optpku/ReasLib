/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.NNReal.Defs

@[expose] public section

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/-- A subset of a type with a real scalar action is a cone when it is closed under
multiplication by nonnegative real scalars. -/
public def IsCone (S : Set E) : Prop :=
  ∀ ⦃a : NNReal⦄ ⦃x : E⦄, x ∈ S → a • x ∈ S

/-- A set is a cone exactly when every nonnegative real scalar multiple of each of its points
remains in the set. -/
public theorem isCone_iff_smul_mem :
    IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S := by
  constructor
  · intro hS a ha x hx
    change ((⟨a, ha⟩ : NNReal) • x) ∈ S
    exact hS hx
  · intro hS
    rintro ⟨a, ha⟩ x hx
    simpa [NNReal.smul_def] using hS ha hx
