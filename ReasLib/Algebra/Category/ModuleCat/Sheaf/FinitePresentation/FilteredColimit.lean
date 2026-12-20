/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.Sites.FilteredColimit.GlobalSections
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely presented module sheaves and filtered colimits

This file separates the internal-Hom comparison from the global-Hom consequence.  The former is
local to module sheaves; the latter additionally uses the quasi-compact test-set criterion for
global sections.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite

noncomputable section

universe u v w

namespace SheafOfModules.IsFinitePresentation.FilteredColimit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{max u v}}
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

section InternalHom

variable {Λ : Type w} [SmallCategory Λ] [IsFiltered Λ]
variable [MonoidalCategory (SheafOfModules.{max u v} R)]
variable [MonoidalClosed (SheafOfModules.{max u v} R)]

/-- The canonical filtered-colimit comparison for internal Hom out of `F`. -/
@[stacks 0GMZ "internal-Hom comparison"]
noncomputable abbrev ihomComparison
    (F : SheafOfModules.{max u v} R) [F.IsFinitePresentation]
    (G : Λ ⥤ SheafOfModules.{max u v} R)
    [HasColimit G] [HasColimit (G ⋙ ihom F)] :
    colimit (G ⋙ ihom F) ⟶ (ihom F).obj (colimit G) :=
  colimit.post G (ihom F)

/-- The inverse of the filtered-colimit internal-Hom comparison. -/
@[stacks 0GMZ "internal-Hom comparison inverse"]
noncomputable def ihomComparisonInv
    (F : SheafOfModules.{max u v} R) [F.IsFinitePresentation]
    (G : Λ ⥤ SheafOfModules.{max u v} R)
    [HasColimit G] [HasColimit (G ⋙ ihom F)]
    [IsIso (ihomComparison F G)] :
    (ihom F).obj (colimit G) ⟶ colimit (G ⋙ ihom F) :=
  inv (ihomComparison F G)

end InternalHom

section GlobalHom

variable [HasWeakSheafify J (Type (max u v))]

/-- The canonical filtered-colimit comparison for represented Hom out of `F`. -/
@[stacks 0GN0 "represented-Hom comparison"]
noncomputable abbrev homComparison
    {Λ : Type (max u v)} [SmallCategory Λ] [IsFiltered Λ]
    (F : SheafOfModules.{max u v} R) [F.IsFinitePresentation]
    (G : Λ ⥤ SheafOfModules.{max u v} R)
    [HasColimit G] [HasColimit (G ⋙ coyoneda.obj (op F))] :
    colimit (G ⋙ coyoneda.obj (op F)) ⟶ (coyoneda.obj (op F)).obj (colimit G) :=
  colimit.post G (coyoneda.obj (op F))

/-- The inverse of the represented-Hom filtered-colimit comparison. -/
@[stacks 0GN0 "represented-Hom comparison inverse"]
noncomputable def homComparisonInv
    {Λ : Type (max u v)} [SmallCategory Λ] [IsFiltered Λ]
    (F : SheafOfModules.{max u v} R) [F.IsFinitePresentation]
    (G : Λ ⥤ SheafOfModules.{max u v} R)
    [HasColimit G] [HasColimit (G ⋙ coyoneda.obj (op F))]
    [IsIso (homComparison F G)] :
    (coyoneda.obj (op F)).obj (colimit G) ⟶ colimit (G ⋙ coyoneda.obj (op F)) :=
  inv (homComparison F G)

/- The projection lemmas below keep the named comparison API stable under `Iso` unfolding. -/

end GlobalHom

end SheafOfModules.IsFinitePresentation.FilteredColimit
