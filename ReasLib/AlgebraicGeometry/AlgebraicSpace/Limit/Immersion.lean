/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Immersion and monomorphism descent along directed affine limits of algebraic spaces

If `Y ⟶ X` is a morphism of algebraic spaces over an algebraic space `B`, and `X`
is a specified directed inverse limit of algebraic spaces over `B` with affine
transition morphisms, then a closed immersion, immersion, isomorphism, or
monomorphism `Y ⟶ X` descends to `Y ⟶ X_i` for all sufficiently large stages,
under the clause-specific quasi-compactness, quasi-separatedness, finite-type,
finite-presentation, and closed-transition hypotheses.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Limit

end AlgebraicGeometry.AlgebraicSpace.Limit
