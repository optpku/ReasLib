/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars.Map
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiniteLocallyFree.Basic

/-!
# Étale and surjective restriction of scalars

If `X' ⟶ X` is étale and `Z ⟶ B` is finite locally free, the induced map
`Res_{Z/B}(X') ⟶ Res_{Z/B}(X)` is representable by algebraic spaces and étale,
and is surjective when `X' ⟶ X` is also surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
