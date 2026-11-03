/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidsOver

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

#check (AlgebraicGeometry.GroupoidsOver.ObstructionTriple : GroupoidsOver S → Type (u + 1))

