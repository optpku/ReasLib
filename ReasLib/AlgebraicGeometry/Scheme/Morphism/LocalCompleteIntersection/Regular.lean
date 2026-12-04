/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.Regular

/-!
# Local complete intersections and regular schemes

This module re-exports the theory of regular schemes, finite type morphisms, and
local complete intersection morphisms. Its imports also cover perfect morphisms
over regular schemes and perfect factors of local complete intersection morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyOfFiniteType

end AlgebraicGeometry.LocallyOfFiniteType

namespace AlgebraicGeometry.LocallyOfType

end AlgebraicGeometry.LocallyOfType

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
