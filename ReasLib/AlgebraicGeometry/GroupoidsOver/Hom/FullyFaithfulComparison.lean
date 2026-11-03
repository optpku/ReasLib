/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.LimitPreserving

/-!
# Fully faithful Hom-colimit comparison

For a 1-morphism of categories fibred in groupoids, full faithfulness of the
comparison `colim 𝒳_{U_i} ⟶ 𝒳_U ×_{𝒴_U} colim 𝒴_{U_i}` along directed affine
inverse limits is the Hom-colimit pullback field of `Hom.LimitPreserving`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TypeCat
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom


namespace FullyFaithfulComparison

end FullyFaithfulComparison

end AlgebraicGeometry.Groupoids.Hom
