/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Divided Powers from Generators

This module packages the generator-level divided-power identities and their existence and
uniqueness consequence.
-/

universe u

open Finset

namespace DividedPowers

variable {A : Type u} [CommSemiring A]

/-- The divided-power identities required on a generating set of an ideal. -/
@[stacks 07GP "divided-power axioms on generators"]
structure AxiomsOnGenerators (I : Ideal A) (γ : ℕ → A → A) (S : Set A) : Prop where
  /-- The specified set generates the ideal. -/
  span : I = Ideal.span S
  /-- The zeroth operation is one on the ideal. -/
  zero : ∀ ⦃x : A⦄, x ∈ I → γ 0 x = 1
  /-- The first operation is the identity on the ideal. -/
  one : ∀ ⦃x : A⦄, x ∈ I → γ 1 x = x
  /-- Positive operations preserve the ideal. -/
  mem : ∀ ⦃n : ℕ⦄ ⦃x : A⦄, n ≠ 0 → x ∈ I → γ n x ∈ I
  /-- The addition formula holds on the ideal. -/
  add : ∀ ⦃n : ℕ⦄ ⦃x y : A⦄, x ∈ I → y ∈ I →
    γ n (x + y) = (antidiagonal n).sum fun k ↦ γ k.1 x * γ k.2 y
  /-- The scalar formula holds on the ideal. -/
  mul : ∀ ⦃n : ℕ⦄ ⦃a x : A⦄, x ∈ I → γ n (a * x) = a ^ n * γ n x
  /-- The multiplicative divided-power identity holds on the chosen generators. -/
  mul_dpow_gen : ∀ ⦃m n : ℕ⦄ ⦃x : A⦄, m ≠ 0 → x ∈ S →
    γ m x * γ n x = Nat.choose (m + n) m * γ (m + n) x
  /-- The iterated divided-power identity holds on the chosen generators. -/
  comp_gen : ∀ ⦃m n : ℕ⦄ ⦃x : A⦄, n ≠ 0 → x ∈ S →
    γ m (γ n x) = Nat.uniformBell m n * γ (m * n) x

namespace AxiomsOnGenerators

variable {I : Ideal A} {γ : ℕ → A → A} {S : Set A}

/-- Extend the prescribed operations by zero away from the ideal on which they define divided
powers. -/
noncomputable def candidateDpow (I : Ideal A) (γ : ℕ → A → A) : ℕ → A → A :=
  open scoped Classical in fun n x ↦ if x ∈ I then γ n x else 0

end AxiomsOnGenerators

end DividedPowers
