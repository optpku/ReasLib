/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.Sites.GlobalSections.Evaluation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections and inverse image

This leaf owns the objectwise comparison used by continuous and cocontinuous site functors.  The
two derived functors are kept as the canonical site-level owners; the chapter need only recall this
comparison and does not choose a second model of either derived category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe uC vC uD vD w

namespace CategoryTheory.SiteAbelianSectionsDerived

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}

/-- The underived sections comparison attached to a continuous functor of sites. -/
@[stacks 03YU "underived sections comparison"]
noncomputable def sectionsIso
    (u : C ⥤ D) [Functor.IsContinuous u JC JD]
    [HasSheafify JC AddCommGrpCat.{w}]
    [HasSheafify JD AddCommGrpCat.{w}]
    (U : C) :
    u.sheafPushforwardContinuous AddCommGrpCat.{w} JC JD ⋙
        siteAbelianSectionsFunctor JC U ≅
      siteAbelianSectionsFunctor JD (u.obj U) :=
  Functor.isoWhiskerRight
    (u.sheafPushforwardContinuousCompSheafToPresheafIso
      AddCommGrpCat.{w} JC JD)
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U))

/-- The underived global-sections comparison, with the terminal-object compatibility from the
`Sites` 7.21.8 hypotheses made explicit. -/
@[stacks 03YU "global sections comparison"]
noncomputable def globalSectionsIso
    (u : C ⥤ D) [Functor.IsContinuous u JC JD]
    [HasSheafify JC AddCommGrpCat.{w}]
    [HasSheafify JD AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor JC AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor JD AddCommGrpCat.{w}]
    (eC : C) (hC : IsTerminal eC) (huC : IsTerminal (u.obj eC)) :
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} JC JD ⋙
        Sheaf.Γ JC AddCommGrpCat.{w}) ≅
      Sheaf.Γ JD AddCommGrpCat.{w} :=
  Functor.isoWhiskerLeft
      (u.sheafPushforwardContinuous AddCommGrpCat.{w} JC JD)
      (Sheaf.ΓNatIsoSheafSectionsOfTerminal JC AddCommGrpCat.{w} hC) ≪≫
    sectionsIso u eC ≪≫
      (Sheaf.ΓNatIsoSheafSectionsOfTerminal JD AddCommGrpCat.{w} huC).symm

/- The bounded-below source view is a degreewise projection of the canonical unbounded
comparison above.  Keeping this as a separate theorem avoids making a particular
`DerivedCategory.homologyFunctor` degree part of the core sections functor. -/

end CategoryTheory.SiteAbelianSectionsDerived
