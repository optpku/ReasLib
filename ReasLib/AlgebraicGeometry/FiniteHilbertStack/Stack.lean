/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Finite Hilbert stacks

Finite locally free lifts along a morphism of stacks in groupoids satisfy
fppf descent, in every natural rank.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.FiniteHilbertStack
