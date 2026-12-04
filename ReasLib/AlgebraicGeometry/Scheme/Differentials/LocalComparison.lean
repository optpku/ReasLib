/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Opens

/-!
# Local comparison for relative differentials

This module brings together determinant and pullback comparisons, syntomic
morphisms, and open restrictions of scheme pullbacks. The latter include the map
from the pullback of compatible open restrictions to the original pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

open PerfectDerived.TorNegOneZero.Determinant

namespace CompatibleComparison

end CompatibleComparison

end AlgebraicGeometry.Scheme.RelativeDifferentials
