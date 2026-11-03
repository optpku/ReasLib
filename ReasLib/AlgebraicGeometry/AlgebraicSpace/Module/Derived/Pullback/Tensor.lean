/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal.PreservesColimits

/-! # Tensor comparison for unbounded derived pullback of étale modules -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.Functor
open CategoryTheory.MonoidalCategory ComplexShape

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
variable {S : Scheme.{u}}

namespace CellTensorPullback

variable {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end CellTensorPullback

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
