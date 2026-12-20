/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural isomorphisms of total right-derived functors

An isomorphism of additive functors induces an isomorphism between any two specified total
right-derived models of those functors.  The localization and the two derived units remain
explicit, so this interface is suitable for transporting a site-level Beck--Chevalley
isomorphism without choosing representatives or inverses in a chapter file.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v u' vD w vH

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u} {D : Type u'} {H : Type w}
variable [Category.{v} C] [Category.{vD} D] [Category.{vH} H]
variable (L : C ⥤ D) (W : MorphismProperty C)
variable {F F' : C ⥤ H} {RF RF' : D ⥤ H}
variable (α : F ⟶ L ⋙ RF) (α' : F' ⟶ L ⋙ RF')
variable [L.IsLocalization W]
variable [RF.IsRightDerivedFunctor α W]
variable [RF'.IsRightDerivedFunctor α' W]

/-- An underived natural isomorphism transported to specified total right-derived functors. -/
@[stacks 05T2 "transport of a natural isomorphism to total right-derived functors"]
noncomputable def natIsoOfIso (e : F ≅ F') : RF ≅ RF' :=
  RF.rightDerivedNatIso RF' α α' W e

-- The isomorphism data are Mathlib's right-derived uniqueness construction; only its
-- naturality/specification laws remain deferred.

end CategoryTheory.Functor.RightDerived
