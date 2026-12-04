/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification

/-!
# Chart constructions for type-valued étale sheafification

This module re-exports the chart constructions used to work with
sheafification on the small étale sites of scheme charts. For an étale map
`V ⟶ U` over a chart `U ⟶ X` of an algebraic space over `S`, the
constructions give `V` its composite map to `S` and exhibit
`V ⟶ U` as a morphism of schemes over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
