/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap38.«38_20_13_1_FlatFunctor»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (ℱ : X.Modules) [ℱ.IsQuasicoherent]
variable (T : Over S)

/- Situation 38.20.13: pulling `ℱ` back to `X ×_S T` and testing flatness over `T`
defines a subterminal contravariant functor on schemes over `S`. -/

#check Scheme.Modules.Flattening.baseChange f ℱ T

