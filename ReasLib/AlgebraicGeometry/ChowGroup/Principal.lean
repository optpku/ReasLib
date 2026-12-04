/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Principal cycles and rational equivalence over a field

This module re-exports the Chow-group construction alongside dimension
functions for schemes over a field, varieties, and catenarity results.
Principal cycles give the relations in the Chow group, while dimension
functions grade cycles by dimension.
-/

@[expose] public section

open CategoryTheory Set

noncomputable section

universe u

namespace AlgebraicGeometry.RationalEquivalence

end AlgebraicGeometry.RationalEquivalence

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
