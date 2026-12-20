/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stably free modules

@stack 0BC3

This file owns stable isomorphism and stable freeness independently of any
chapter-facing source file.
-/

universe u v w

namespace Module

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable (N : Type w) [AddCommGroup N] [Module R N]

/-- Definition 15.3.1 (1): two modules are stably isomorphic when adjoining finite free summands
makes them linearly equivalent. -/
@[stacks 0BC3 "(1), stable isomorphism"]
def StablyIsomorphic : Prop :=
  ∃ m n : ℕ, Nonempty ((M × (Fin m → R)) ≃ₗ[R] (N × (Fin n → R)))

/-- Definition 15.3.1 (2): a module is stably free when it is stably isomorphic to a free module. -/
@[stacks 0BC3 "(2), stably free module"]
class StablyFree : Prop where
  /-- A free module stably isomorphic to the given module. -/
  exists_free :
    ∃ (F : Type (max u v)) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Free R F),
      StablyIsomorphic R M F

namespace StablyFree

end StablyFree

end Module

open CategoryTheory

/-- The object property of finite stably free `R`-modules. -/
@[stacks 0BC3 "finite stably free module property"]
abbrev finiteStablyFreeModuleProperty (R : Type u) [Ring R] : ObjectProperty (ModuleCat R) :=
  fun M ↦ Module.Finite R M ∧ Module.StablyFree R M
