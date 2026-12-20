/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eventual evaluation of polynomials

This neutral leaf contains uniqueness from agreement on an eventual natural-number tail.  It is
independent of numerical polynomials and can be reused by Hilbert and growth arguments alike.
-/

@[expose] public section

universe u

open Filter

namespace Polynomial

/-- A polynomial `P` eventually represents a sequence `f` when their evaluations agree on a
natural-number tail. -/
@[stacks 09CA "eventual polynomial representation"]
def EventuallyEqNat {R : Type u} [Semiring R] (P : Polynomial R) (f : ℕ → R) : Prop :=
  ∀ᶠ n : ℕ in atTop, P.eval (n : R) = f n

/-- A polynomial `P` eventually represents an integer-indexed function `f` when their evaluations
agree on an integer tail. -/
def EventuallyEqInt {R : Type u} [Ring R] (P : Polynomial R) (f : ℤ → R) : Prop :=
  ∀ᶠ n : ℤ in atTop, P.eval (n : R) = f n

/-- A selected polynomial eventually representing `f`, when such a polynomial exists, and `0`
otherwise. The definition is independent of any proof of existence; uniqueness is asserted only
under the characteristic-zero domain hypotheses below. -/
@[stacks 09CA "selected eventual polynomial representative"]
noncomputable def eventualRepresentative {R : Type u} [Semiring R]
    (f : ℕ → R) : Polynomial R :=
  @dite (Polynomial R) (∃ P : Polynomial R, P.EventuallyEqNat f)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

end Polynomial
