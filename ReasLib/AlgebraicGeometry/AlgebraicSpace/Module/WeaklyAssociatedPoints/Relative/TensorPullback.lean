/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.WeaklyAssociatedPoints.Relative.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.TensorPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Weakly associated points of a tensor with pullback

For a locally finite-type morphism of algebraic spaces, a finite-type
quasi-coherent module that is flat at a point over the target, and a
quasi-coherent module on the target, the point is weakly associated to the
tensor with pullback exactly when it belongs to the relative assassin and
its image is weakly associated to the base module. If flatness holds at
every point, the weakly associated locus is the relative assassin intersected
with the preimage of the weakly associated locus of the base module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
