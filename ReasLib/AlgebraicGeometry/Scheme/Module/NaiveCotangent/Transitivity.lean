/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Transitivity

/-!
# Transitivity for naive cotangent complexes

This module re-exports the naive cotangent complex and the ringed-space
transitivity constructions. For composable maps `X ⟶ Y ⟶ Z`, the latter
provide the tower of inverse-image structure sheaves on `X` and identify
the iterated inverse image from `Z` with the inverse image along the
composite.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
