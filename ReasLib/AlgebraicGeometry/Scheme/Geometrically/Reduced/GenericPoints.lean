/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.Localization
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.MinimalPrime

/-!
# Geometric Reducedness at Generic Points

This leaf records specialization and generic-point criteria for geometric
reducedness of schemes over a field.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

namespace geometricallyReducedAt

end geometricallyReducedAt

namespace geometricallyReduced

end geometricallyReduced

end AlgebraicGeometry.SchemeOverField
