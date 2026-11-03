/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat

/-!
# Existence of a monomorphic singleton over a point

For an algebraic stack `X` and a point `x : Points X`, the existence of a
monomorphism from a singleton algebraic stack whose image is `{x}` is equivalent
to the reduced version of that existence, and to the existence of a monomorphism
together with a surjective flat field-valued point sent to `x`. When these hold,
there is a unique strictly full subcategory of `X` that is a reduced locally
Noetherian singleton mapping to `x`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsMonoSingletonAt

end existsMonoSingletonAt

namespace existsReducedMonoSingletonAt

end existsReducedMonoSingletonAt

namespace existsMonoSurjectiveFlatSpecFieldAt

end existsMonoSurjectiveFlatSpecFieldAt

namespace IsResidualGerbe

end IsResidualGerbe

namespace HasResidualGerbe

end HasResidualGerbe

end AlgebraicGeometry.AlgebraicStack
