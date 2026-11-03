/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Tensor

/-! # Invertibility of the derived pullback tensor comparison -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory CategoryTheory.Functor ComplexShape

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace CellTensorPullback

end CellTensorPullback

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
