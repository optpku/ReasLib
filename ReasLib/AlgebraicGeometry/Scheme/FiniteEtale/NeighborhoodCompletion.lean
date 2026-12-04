/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Neighborhood

/-!
# Open neighborhoods and restriction of coherent formal modules

This module re-exports stagewise restriction of coherent formal modules and
its exactness properties. It also exposes finite étale covers and the
indexing order of open neighborhoods of a closed subscheme, with the
closed subscheme as an extra bottom index.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

variable {X : Scheme.{u}} [IsNoetherian X]

end AlgebraicGeometry.Scheme.CoherentCompletion

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
