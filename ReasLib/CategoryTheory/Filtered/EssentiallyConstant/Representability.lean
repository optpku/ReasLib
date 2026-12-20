/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

-- Import decisions:
-- * `Filtered.Basic` supplies filtered and cofiltered indexing categories.
-- * `RepresentedBy` supplies the universal-element formulation.
-- * `TFAE` is public because the source-facing aggregate criteria use `List.TFAE`.
-- * `Types.Colimits` and `FunctorCategory.Basic` support the Hom-colimit natural
--   transformations.
-- * `EssentiallyConstant.Limits` supplies the canonical (co)limit presentations.
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representability criteria for essentially constant diagrams

For filtered and cofiltered diagrams, essential constancy can be read from the canonical
comparison between a colimit of Hom-presheaves and the Hom-presheaf of a cone vertex. The
source-facing `List.TFAE` results are accompanied by direct equivalences, so applications do not
need to select numbered entries from a TFAE list.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.Functor Opposite
open scoped CategoryTheory

universe uI vI uC vC

namespace CategoryTheory

namespace Limits.Cocone

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]

/-- The canonical comparison `colim_i Hom(-, M.obj i) ⟶ Hom(-, c.pt)` induced by a cocone. -/
noncomputable def comparison {M : I ⥤ C} (c : Cocone M) :
    colimit (M ⋙ uliftYoneda.{uI}) ⟶ uliftYoneda.{uI}.obj c.pt :=
  colimit.desc (M ⋙ uliftYoneda.{uI}) (uliftYoneda.{uI}.mapCocone c)

end Limits.Cocone

namespace Limits.Cone

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]

/-- The canonical comparison `colim_i Hom(M.obj i, -) ⟶ Hom(c.pt, -)` induced by a cone. -/
noncomputable def comparison {M : I ⥤ C} (c : Cone M) :
    colimit (M.op ⋙ uliftYoneda.{uI}) ⟶
      uliftYoneda.{uI}.obj (Opposite.op c.pt) :=
  colimit.desc (M.op ⋙ uliftYoneda.{uI}) (uliftYoneda.{uI}.mapCocone c.op)

end Limits.Cone

namespace IsFiltered

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]
variable [IsFiltered I] (M : I ⥤ C)

end IsFiltered

namespace IsCofiltered

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]
variable [IsCofiltered I] (M : I ⥤ C)

end IsCofiltered

end CategoryTheory
