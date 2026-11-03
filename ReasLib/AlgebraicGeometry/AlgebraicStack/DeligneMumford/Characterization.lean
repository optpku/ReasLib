/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object

/-!
# Characterizations of DM algebraic stacks

An algebraic stack is DM if and only if it is Deligne-Mumford if and only if
it admits a surjective étale morphism from a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsDM

end AlgebraicGeometry.AlgebraicStack.IsDM
