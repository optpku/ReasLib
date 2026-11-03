/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fibered

/-!
# Fibred-category closure data for locally induced two-fibre products

This specialization supplies the hom-property instances that make the generic locally induced
construction available for fibred categories and cartesian functors.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

/- Proof strategy: bundle the two selected legs with their stored
`BasedFunctor.PreservesStronglyCartesian` witnesses and apply the canonical
`FiberedCategoryOver.pseudoPullbackIsFibered` bridge. -/

/- Proof strategy: unfold the class fields and use
`BasedCategory.PseudoPullback.fstPreservesStronglyCartesian` and
`BasedCategory.PseudoPullback.sndPreservesStronglyCartesian`. -/

/- Proof strategy: the class field is the reverse implication of
`BasedCategory.PseudoPullback.preservesStronglyCartesian_iff`. -/

end FiberedCategoryOver

end CategoryTheory
