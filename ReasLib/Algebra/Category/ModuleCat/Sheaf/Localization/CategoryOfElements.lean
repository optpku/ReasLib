/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of module sheaves at a sheaf

This file owns restriction to the category-of-elements presentation of the
slice topos at a set-valued sheaf.  Its left adjoint is exposed both abstractly
and as presheaf pullback followed by module sheafification.  The presheaf-level
API records the canonical direct-sum map indexed by the sections of the
localizing sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace PresheafOfModules.Localization.AtSheaf

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ RingCat.{w}) (F : Cᵒᵖ ⥤ Type v)

/-- The ring presheaf on the opposite category of elements of `F`. -/
abbrev ring : F.Elementsᵒᵖᵒᵖ ⥤ RingCat.{w} :=
  (CategoryTheory.Presheaf.elementsOpProjection F).op ⋙ R

/-- Restriction of module presheaves to the category of elements of `F`. -/
@[stacks 04IE "(2), presheaf restriction"]
noncomputable abbrev restriction :
    PresheafOfModules.{z} R ⥤ PresheafOfModules.{z} (ring R F) :=
  PresheafOfModules.pushforward (𝟙 (ring R F))

section LowerShriek

variable [(restriction R F).IsRightAdjoint]

/-- Lower shriek from the category of elements, defined as the left adjoint of restriction. -/
@[stacks 04IE "(4), presheaf lower shriek"]
noncomputable abbrev lowerShriek :
    PresheafOfModules.{z} (ring R F) ⥤ PresheafOfModules.{z} R :=
  (restriction R F).leftAdjoint

/-- Lower shriek is left adjoint to restriction to the category of elements. -/
noncomputable def lowerShriekRestrictionAdj :
    lowerShriek R F ⊣ restriction R F :=
  Adjunction.ofIsRightAdjoint (restriction R F)

/-- The object of the localization site determined by `s ∈ F(V)`. -/
abbrev sectionObject (V : C) (s : F.obj (op V)) : F.Elementsᵒᵖ :=
  op (Functor.elementsMk F (op V) s)

/-- The module fiber of `G` above a section `s ∈ F(V)`. -/
abbrev fiberModule
    (G : PresheafOfModules.{z} (ring R F)) (V : C) (s : F.obj (op V)) :
    ModuleCat.{z} (R.obj (op V)) :=
  G.obj (op (sectionObject F V s))

/-- The summand indexed by `s ∈ F(V)` maps canonically to lower shriek evaluated at `V`. -/
noncomputable def summandToLowerShriek
    (G : PresheafOfModules.{z} (ring R F)) (V : C) (s : F.obj (op V)) :
    fiberModule R F G V s ⟶
      ((lowerShriek R F).obj G).obj (op V) :=
  ((lowerShriekRestrictionAdj R F).unit.app G).app (op (sectionObject F V s))

/-- The canonical map from the direct sum over `s ∈ F(V)` to lower shriek at `V`. -/
@[stacks 04IE "(4), direct-sum map"]
noncomputable def coproductToLowerShriek
    (G : PresheafOfModules.{z} (ring R F)) (V : C)
    [HasCoproduct (fun s : F.obj (op V) ↦ fiberModule R F G V s)] :
    (∐ fun s : F.obj (op V) ↦ fiberModule R F G V s) ⟶
      ((lowerShriek R F).obj G).obj (op V) :=
  Sigma.desc (summandToLowerShriek R F G V)

end LowerShriek

end PresheafOfModules.Localization.AtSheaf

namespace SheafOfModules.Localization.AtSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) (F : Sheaf J (Type v))

section LowerShriek

end LowerShriek

section Construction

namespace LowerShriekPresheaf

end LowerShriekPresheaf

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

end Sheafification

end Construction

end SheafOfModules.Localization.AtSheaf
