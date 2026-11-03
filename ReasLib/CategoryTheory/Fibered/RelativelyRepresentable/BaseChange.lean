/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.Representable.Slice
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.HomProperty
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relatively representable morphisms of categories fibred in groupoids

The ordinary fixed-universe base-change construction, its relative-representability predicate,
and the corresponding bicategorical hom-property closure API.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Proof strategy: unfold `relativelyRepresentable.homProperty`. -/

namespace relativelyRepresentable

/- Proof strategy: base-change `e.hom` along a slice morphism. The resulting first projection is
equivalent over the slice base to that slice fibration, hence is representable by
`slice.isRepresentable` and equivalence transport. -/

/- Proof strategy: identify every base change of `𝟙 X` with the corresponding slice fibration
and transport representability across that bicategorical equivalence. -/

/- Proof strategy: express a base change of `F ≫ G` as the iterated base change first by `G`
and then by `F`; use `hG` to replace the first stage by a slice and apply `hF`, transporting
representability across the canonical associativity comparison. -/

/- Proof strategy: use `id_mem` and `comp_mem` for the two class fields. -/

/- Proof strategy: for a bilimit pseudopullback of `F : X ⟶ S` and a relatively representable
`G : Y ⟶ S`, base-change the first projection by a slice leg into its source. Reassociate the
resulting iterated pseudopullback with the base change of `G` along the composite slice leg
`slice U ⟶ X ⟶ S`, then transport representability across the canonical equivalence. -/

/- Proof strategy: whisker the given invertible `2`-cell with every slice leg, use the induced
isomorphism between the two base changes, and transport `IsRepresentable` across the resulting
bicategorical equivalence. -/

end relativelyRepresentable

end FiberedCategoryOver.Groupoids

end CategoryTheory
