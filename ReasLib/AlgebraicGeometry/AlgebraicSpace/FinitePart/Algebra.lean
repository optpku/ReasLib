/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Boolean
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Sheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Data.ZMod.Basic

/-! # Algebra operations on finite-part sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open TopologicalSpace FinitePart

namespace FinitePart

namespace Fiber

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    {T : Over S} {a : ofOver T ⟶ Y}

end Fiber
end FinitePart

open FinitePart

end AlgebraicGeometry.AlgebraicSpace
