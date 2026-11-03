/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.GroupoidTarget
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Maps of setoid fibrations representable by algebraic spaces

A 1-morphism of categories fibred in setoids over `(Sch/S)_fppf` is representable
by algebraic spaces if and only if the induced map of fiberwise isomorphism-class
presheaves is, using their associated discrete groupoid fibrations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver
open Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
