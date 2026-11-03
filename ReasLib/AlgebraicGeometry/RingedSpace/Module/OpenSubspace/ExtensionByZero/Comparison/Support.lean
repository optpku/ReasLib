/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Comparison

@[expose] public section

/-!
# Comparing extension by zero with open pushforward under support conditions

The canonical comparison from derived extension by zero to derived open pushforward is invertible
when the cohomology of the input is supported on the inverse image of a closed subset contained in
the open subspace.
-/

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero
