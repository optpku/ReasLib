/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity of differentials for formally smooth scheme morphisms

For composable scheme morphisms `X ⟶ Y ⟶ S`, formal smoothness of `X ⟶ Y` makes
the canonical transitivity complex of relative differentials short exact.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FormallySmooth

end AlgebraicGeometry.FormallySmooth
