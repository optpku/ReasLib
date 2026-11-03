/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldCover
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced

/-!
# Reduced singleton algebraic spaces

An algebraic space over a scheme is reduced with a singleton space of points if
and only if it admits a surjective flat morphism from the spectrum of a field,
and if and only if it admits such a morphism that is moreover locally of finite
type.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsSurjectiveFlatSpecField

end existsSurjectiveFlatSpecField

namespace existsLocallyOfFiniteTypeSurjectiveFlatSpecField

end existsLocallyOfFiniteTypeSurjectiveFlatSpecField

namespace ReducedSingleton

end ReducedSingleton

end AlgebraicGeometry.AlgebraicSpace
