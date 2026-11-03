/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Descent of relative flatness of quasi-coherent modules on algebraic spaces

Pointwise relative flatness of a quasi-coherent module over a morphism of algebraic spaces is
detected by pullback along a morphism that is flat at the given point. Globally, pullback along
a surjective flat morphism detects relative flatness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
