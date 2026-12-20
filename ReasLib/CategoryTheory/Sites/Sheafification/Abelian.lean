/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Sheafification of abelian-group-valued presheaves

For a site whose objects lie in universe `u` and morphisms lie in universe `v`,
the inclusion of sheaves valued in `AddCommGrpCat.{max u v}` into presheaves has
a left adjoint. The instance `hasWeakSheafify_addCommGrp` applies the plus
construction twice, using that the forgetful functor to types preserves filtered
colimits indexed by the opposite of the poset of covering sieves.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits

/-- Abelian-group-valued presheaves on any site admit weak sheafification at the
universe of the site's objects and morphisms. -/
instance (priority := 2000) hasWeakSheafify_addCommGrp
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{max u v} := by
  let hcolim : ∀ U : C,
      PreservesColimitsOfShape (J.Cover U)ᵒᵖ
        (forget AddCommGrpCat.{max u v}) := fun U ↦
    @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
      (forget AddCommGrpCat.{max u v}) inferInstance _ _
      (@isFiltered_op_of_isCofiltered _ _
        (isCofiltered_of_semilatticeInf_nonempty (J.Cover U)))
  exact (@plusPlusAdjunction _ _ J AddCommGrpCat.{max u v}
    _ _ _ _ _ _ _ _ hcolim _).isRightAdjoint

end CategoryTheory
