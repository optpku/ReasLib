/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism

/-!
# Dominant morphisms of algebraic spaces

A morphism of algebraic spaces is dominant when the induced map on associated
point spaces has dense image. The canonical topology on `Points` is
characterized rather than constructed, so competing topologies remain explicit
parameters.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Dominant

end Dominant

end AlgebraicGeometry.AlgebraicSpace
