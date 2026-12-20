/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Extension-by-zero maps for presheaves on a slice

For an abelian-group-valued presheaf on the slice over `U`, every arrow `V ⟶ U`
gives a map from the corresponding slice value to the left Kan extension evaluated
at `V`. This map is a component of the left Kan extension unit. The module assembles
these maps into a comparison from the coproduct indexed by all arrows `V ⟶ U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

noncomputable section

namespace CategoryTheory.Over.Forget.LeftKanExtension

variable {C : Type u} [Category.{v} C]

/-- The canonical map from the value on a slice object to the value of the left Kan extension
along the forgetful functor. -/
noncomputable def extensionByZeroSummand
    (U : C) (F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{max u v w})
    [((Over.forget U).op).HasLeftKanExtension F]
    (V : C) (φ : V ⟶ U) :
    F.obj (op (Over.mk φ)) ⟶
      ((Over.forget U).op.leftKanExtension F).obj (op V) :=
  ((Over.forget U).op.leftKanExtensionUnit F).app (op (Over.mk φ))

/-- The canonical morphism from the coproduct of the slice values indexed by arrows `V ⟶ U`
to the value at `V` of the left Kan extension along the forgetful functor. -/
noncomputable def extensionByZeroCoproductMap
    (U : C) (F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{max u v w})
    [((Over.forget U).op).HasPointwiseLeftKanExtension F]
    (V : C) :
    (∐ fun φ : V ⟶ U ↦ F.obj (op (Over.mk φ))) ⟶
      ((Over.forget U).op.leftKanExtension F).obj (op V) :=
  Sigma.desc (extensionByZeroSummand U F V)

end CategoryTheory.Over.Forget.LeftKanExtension
