/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Coefficients
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive ringed-site Cech complexes

This file identifies a module-valued Cech complex on a slice site, after forgetting the module
structure over the ring of sections of the covered object, with the ordinary additive Cech complex
of the restricted underlying presheaf.  The comparison is natural in the module presheaf and is
independent of ringed-space or chapter-specific constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.Cech.Underlying

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J RingCat) (U : C)

/-- Pointwise forgetting from presheaves of modules over `𝒪(U)` to additive presheaves. -/
abbrev pointwiseForget :
    ((Over U)ᵒᵖ ⥤ ModuleCat.{w} (𝒪.obj.obj (op U))) ⥤
      ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (Functor.whiskeringRight (Over U)ᵒᵖ
    (ModuleCat.{w} (𝒪.obj.obj (op U))) AddCommGrpCat.{w}).obj
      (forget₂ (ModuleCat.{w} (𝒪.obj.obj (op U))) AddCommGrpCat.{w})

/-- Restricting scalars to `𝒪(U)` and then forgetting them leaves the underlying additive
presheaf unchanged. -/
@[stacks 01EI "forget restricted section scalars"]
noncomputable def forgetSectionsIso :
    PresheafOfModules.forgetToPresheafModuleCat
        (op (Over.mk (𝟙 U))) (SheafOfModules.RingedSite.overInitial U) ⋙
        pointwiseForget 𝒪 U ≅
      PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ 𝒪.obj) :=
  Iso.refl _

/-- Forgetting scalar structure on slice sections canonically gives the restriction of the
underlying additive presheaf to the slice. -/
@[stacks 01EI "underlying additive sections on a slice"]
noncomputable def sectionsIso :
    SheafOfModules.RingedSite.sectionsOnOver 𝒪 U ⋙ pointwiseForget 𝒪 U ≅
      PresheafOfModules.toPresheaf 𝒪.obj ⋙ restrictPresheafToOver U :=
  Functor.associator
      (PresheafOfModules.pushforward₀ (Over.forget U) 𝒪.obj)
      (PresheafOfModules.forgetToPresheafModuleCat
        (op (Over.mk (𝟙 U))) (SheafOfModules.RingedSite.overInitial U))
      (pointwiseForget 𝒪 U) ≪≫
    Functor.isoWhiskerLeft
      (PresheafOfModules.pushforward₀ (Over.forget U) 𝒪.obj)
      (forgetSectionsIso 𝒪 U) ≪≫
    PresheafOfModules.pushforward₀CompToPresheaf (Over.forget U) 𝒪.obj

variable [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)

/-- The module-valued slice Cech complex after forgetting the `𝒪(U)`-module structure. -/
abbrev complexSource :
    PresheafOfModules.{w} 𝒪.obj ⥤ CochainComplex AddCommGrpCat.{w} ℕ :=
  SheafOfModules.RingedSite.cechComplex 𝒪 U family ⋙
    (forget₂ (ModuleCat.{w} (𝒪.obj.obj (op U))) AddCommGrpCat.{w}).mapHomologicalComplex
      (ComplexShape.up ℕ)

/-- The ordinary additive Cech complex of the underlying presheaf restricted to the slice. -/
abbrev complexTarget :
    PresheafOfModules.{w} 𝒪.obj ⥤ CochainComplex AddCommGrpCat.{w} ℕ :=
  PresheafOfModules.toPresheaf 𝒪.obj ⋙
    restrictPresheafToOver U ⋙ cechComplexFunctor family

end SheafOfModules.RingedSite.Cech.Underlying
