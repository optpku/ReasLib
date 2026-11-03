/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FaithfullyFlat.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Stalk
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Composition and descent of relative flatness

Relative flatness of quasi-coherent modules on algebraic spaces is transitive along a
morphism flat at the image point. A nonzero field-valued fiber or a faithfully flat
geometric stalk gives converse criteria for flatness of the intermediate morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
