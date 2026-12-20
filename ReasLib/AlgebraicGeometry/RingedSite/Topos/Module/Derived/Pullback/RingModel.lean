/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.CategoryTheory.Sites.TypeSheafification

/-! # Cell models for derived pullback over sheaves of rings -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w t

namespace RingedSite.ToposHom.DerivedPullbackCellModel

private instance (priority := 50) addLimits [UnivLE.{t, w}] :
    HasLimitsOfSize.{t, t} AddCommGrpCat.{w} :=
  hasLimitsOfSizeOfUnivLE.{w, w, t, t} _

private instance (priority := 50) typeLimits [UnivLE.{t, w}] :
    HasLimitsOfSize.{t, t} (Type w) :=
  hasLimitsOfSizeOfUnivLE.{w, w, t, t} _

private instance (priority := 50) addColimits [UnivLE.{t, w}] :
    HasColimitsOfSize.{t, t} AddCommGrpCat.{w} :=
  hasColimitsOfSizeOfUnivLE.{w, w, t, t} _

private instance (priority := 50) typeColimits [UnivLE.{t, w}] :
    HasColimitsOfSize.{t, t} (Type w) :=
  hasColimitsOfSizeOfUnivLE.{w, w, t, t} _

private instance (priority := 50) forgetLimits [UnivLE.{t, w}] :
    PreservesLimitsOfSize.{t, t} (forget AddCommGrpCat.{w}) :=
  @preservesLimitsOfSize_of_univLE _ _ _ _ (forget AddCommGrpCat.{w})
    (inferInstance : UnivLE.{t, w}) (inferInstance : UnivLE.{t, w})
    (inferInstance : PreservesLimitsOfSize.{w, w} (forget AddCommGrpCat.{w}))

private instance (priority := 50) forgetFiltered [UnivLE.{t, w}] :
    PreservesFilteredColimitsOfSize.{t, t} (forget AddCommGrpCat.{w}) :=
  @preservesFilteredColimitsOfSize_of_univLE _ _ _ _ (forget AddCommGrpCat.{w})
    (inferInstance : UnivLE.{t, w}) (inferInstance : UnivLE.{t, w})
    (inferInstance : PreservesFilteredColimitsOfSize.{w, w} (forget AddCommGrpCat.{w}))

private instance forgetCoverColimits {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] (U : C) :
    PreservesColimitsOfShape (J.Cover U)ᵒᵖ (forget AddCommGrpCat.{w}) :=
  @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
    (forget AddCommGrpCat.{w}) (inferInstance : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget AddCommGrpCat.{w})) _ _
    (@isFiltered_op_of_isCofiltered _ _
      (isCofiltered_of_semilatticeInf_nonempty (J.Cover U)))

variable [UnivLE.{max u v, w}]

end RingedSite.ToposHom.DerivedPullbackCellModel
