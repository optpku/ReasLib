/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Specializations

/-!
# Canonical base fibres of finite Hilbert stacks

The identity fibration on `(Sch/S)_fppf` supplies the canonical fibre objects and
comparison isomorphisms used to specialise `H_d(𝒳/𝒴)` to `H_d(𝒳) = H_d(𝒳/S)`
and `H_d = H_d(S/S)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
