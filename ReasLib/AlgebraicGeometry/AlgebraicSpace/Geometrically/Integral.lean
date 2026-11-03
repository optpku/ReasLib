/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral

/-!
# Geometric integrality and integral field base changes

Geometric integrality of an algebraic space over a field is equivalent to
integrality after every field extension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {k : Type u} [Field k]

namespace GeometricallyIntegral

end GeometricallyIntegral

end AlgebraicGeometry.AlgebraicSpace
