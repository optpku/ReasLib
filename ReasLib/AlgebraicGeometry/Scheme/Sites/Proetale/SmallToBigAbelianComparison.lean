/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Small-to-big pro-étale comparison on abelian sheaves

The morphism of sites `π_S` induced by `ProEt.forget` has abelian inverse image
`π_S⁻¹`, direct image `π_{S,*} = i_S⁻¹`, and unbounded derived adjunction
`π_S⁻¹ ⊣ Rπ_{S,*}`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

section

variable (S : Scheme.{u})

/-- The small-to-big inclusion `ProEt.forget` is a morphism of sites from the big
pro-étale slice to the small pro-étale site. -/
instance forget_isMorphismOfSites :
    IsMorphismOfSites (topology S) (proetaleTopology.over S) (ProEt.forget S) :=
  inferInstance

variable [HasSheafify (topology S) AddCommGrpCat.{u + 1}]
variable [HasSheafify (proetaleTopology.over S) AddCommGrpCat.{u + 1}]
variable [∀ P : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (ProEt.forget S).op.HasLeftKanExtension P]

/-- Inverse image `π_S⁻¹` on abelian sheaves along the small-to-big pro-étale inclusion. -/
abbrev piInverseImage :
    Sheaf (topology S) AddCommGrpCat.{u + 1} ⥤
      Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} :=
  (ProEt.forget S).sheafPullback AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

/-- Direct image `π_{S,*}` on abelian sheaves, equal to restriction `i_S⁻¹` along the
small-to-big inclusion. -/
abbrev piPushforward :
    Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} ⥤
      Sheaf (topology S) AddCommGrpCat.{u + 1} :=
  (ProEt.forget S).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

/-- Sheaf-level adjunction `π_S⁻¹ ⊣ π_{S,*}`. -/
def piAdjunction : piInverseImage S ⊣ piPushforward S :=
  (ProEt.forget S).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

end

end AlgebraicGeometry.Scheme.ProEt
