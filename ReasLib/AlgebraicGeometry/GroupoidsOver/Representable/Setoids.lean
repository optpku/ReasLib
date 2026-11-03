/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Algebraic-space representability and fiberwise isomorphism classes

A category fibred in groupoids over `(Sch/S)_fppf` is representable by an algebraic
space exactly when it is fibred in setoids and its presheaf of fiberwise isomorphism
classes is an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
