/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FppfSheaf
public import Mathlib.CategoryTheory.Sites.Sheaf

/-! # The fppf sheaf of actual finite-part pairs -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FinitePart.Point

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end FinitePart.Point

namespace FinitePart

end FinitePart

namespace FinitePart

end FinitePart

end AlgebraicGeometry.AlgebraicSpace
