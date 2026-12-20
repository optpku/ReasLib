/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Sections of type-valued functors at initial and terminal objects

This leaf owns the initial-evaluation description of compatible sections of a type-valued functor
and its contravariant terminal-object specialization. Module-presheaf and sheaf APIs should build
on this result rather than reconstructing compatible families separately on each slice category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Functor

variable {J : Type u} [Category.{v} J]

/-- Compatible sections of a type-valued functor are determined by their value at an initial
object. -/
noncomputable def sectionsEquivInitial
    (F : J ⥤ Type w) (I : J) (hI : IsInitial I) :
    F.sections ≃ F.obj I :=
  (Types.isLimitEquivSections (limitOfDiagramInitial hI F)).symm

variable {C : Type u} [Category.{v} C]

/-- Compatible sections of a contravariant type-valued functor are determined by their value at a
terminal object. -/
noncomputable def sectionsEquivTerminal
    (F : Cᵒᵖ ⥤ Type w) (T : C) (hT : IsTerminal T) :
    F.sections ≃ F.obj (op T) :=
  sectionsEquivInitial F (op T) hT.op

section Over

variable {U : C}

/-- Sections of a contravariant type-valued functor on `C / U` are equivalent to its value at the
terminal object `U ⟶ U`. -/
noncomputable def overSectionsEquivEvaluation
    (F : (Over U)ᵒᵖ ⥤ Type w) :
    F.sections ≃ F.obj (op (Over.mk (𝟙 U))) :=
  sectionsEquivTerminal F (Over.mk (𝟙 U)) Over.mkIdTerminal

end Over

end CategoryTheory.Functor
