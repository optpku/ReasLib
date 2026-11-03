/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Forgetful
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects

/-!
# Limit preservation for finite Hilbert stacks

The canonical finite Hilbert forgetful morphism is limit preserving on objects
when the original morphism is representable by algebraic spaces and locally of
finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
