/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
public import ReasLib.CategoryTheory.Functor.SectionsTerminal

/-!
# Sections of module presheaves on categories with a terminal object

This leaf specializes the topology-free terminal-evaluation description in
`CategoryTheory.Functor.SectionsTerminal` to module presheaves. The main construction applies to
an arbitrary `RingCat`-valued presheaf on any category with a chosen terminal object; the
slice-site spelling is a thin specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- Compatible sections of a module presheaf are determined by their value at a terminal object. -/
noncomputable def sectionsEquivTerminal
    (M : PresheafOfModules.{z} R) (T : C) (hT : IsTerminal T) :
    M.sections ≃ M.obj (op T) :=
  CategoryTheory.Functor.sectionsEquivTerminal
    (M.presheaf ⋙ CategoryTheory.forget _) T hT

section Over

variable {U : C} {Rover : (Over U)ᵒᵖ ⥤ RingCat.{w}}

/-- Sections of a module presheaf on `C / U` are equivalent to its value at the terminal object
`U ⟶ U`. -/
noncomputable def overSectionsEquivEvaluation
    (M : PresheafOfModules.{z} Rover) :
    M.sections ≃ M.obj (op (Over.mk (𝟙 U))) :=
  sectionsEquivTerminal M (Over.mk (𝟙 U)) Over.mkIdTerminal

end Over

end PresheafOfModules

namespace PresheafOfModules

variable {D : Type u} [Category.{v} D] {R : Dᵒᵖ ⥤ RingCat.{w}}

/-- Sections of the restriction of a module presheaf to `D / U` are equivalent to the original
module's value at `U`. -/
noncomputable def sectionsOverEquiv
    (M : PresheafOfModules.{z} R) (U : D) :
    (M.over U).sections ≃ M.obj (op U) :=
  overSectionsEquivEvaluation (M.over U)

end PresheafOfModules
