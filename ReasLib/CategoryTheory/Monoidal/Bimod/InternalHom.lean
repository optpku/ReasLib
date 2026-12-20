/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative internal Hom for bimodule objects

Let `N` be an `(A, B)`-bimodule in a monoidal category with a chosen right internal Hom.  This file constructs
`Hom_B(N, -)` as the equalizer imposing compatibility with the right `B`-actions.  It is the
right adjoint of balanced tensoring with `N`.  The construction is independent of rings,
gradings, complexes, and sheaves.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasEqualizers C] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {A B : Mon C}

/-- Balanced tensoring with an `(A, B)`-bimodule, restricted to right-module categories. -/
@[stacks 0FR6 "relative tensor functor on right modules"]
noncomputable abbrev tensorWith (N : Bimod A B) : RightModule A ⥤ RightModule B :=
  tensorRight N

namespace InternalHom

/-! The first layer records source-order currying through ReasLib's right internal-Hom owner. -/

variable (H : RightInternalHom C)

/-- The ambient right internal-Hom functor, right adjoint to tensoring on the right by `X`. -/
noncomputable abbrev ambient (X : C) : C ⥤ C := H.hom.obj (op X)

/-- Source-order currying in the chosen ambient right internal Hom. -/
noncomputable abbrev ambientHomEquiv (X W Y : C) :
    (W ⊗ X ⟶ Y) ≃ (W ⟶ (ambient H X).obj Y) :=
  H.homEquiv X W Y

/-- Evaluation for source-order ambient internal Hom. -/
noncomputable abbrev ambientEvaluation (X Y : C) :
    (ambient H X).obj Y ⊗ X ⟶ Y := H.ev X Y

variable (N : Bimod A B)

/-- Precomposition with the right `B`-action on `N`. -/
noncomputable def preAction (L : RightModule B) :
    (ambient H N.X).obj L.X ⟶ (ambient H (N.X ⊗ B.X)).obj L.X :=
  ambientHomEquiv H (N.X ⊗ B.X) _ _
    (((ambient H N.X).obj L.X ◁ N.actRight) ≫ ambientEvaluation H N.X L.X)

/-- Postcomposition with the right `B`-action on `L`. -/
noncomputable def postAction (L : RightModule B) :
    (ambient H N.X).obj L.X ⟶ (ambient H (N.X ⊗ B.X)).obj L.X :=
  ambientHomEquiv H (N.X ⊗ B.X) _ _
    ((α_ ((ambient H N.X).obj L.X) N.X B.X).inv ≫
      (ambientEvaluation H N.X L.X ▷ B.X) ≫ L.actRight)

/-- The object of right `B`-linear maps from `N` to `L`. -/
@[stacks 0FR6 "relative internal Hom object"]
noncomputable abbrev carrier (L : RightModule B) : C :=
  equalizer (preAction H N L) (postAction H N L)

/-- The inclusion of right `B`-linear maps into the ambient internal Hom. -/
noncomputable abbrev inclusion (L : RightModule B) :
    carrier H N L ⟶ (ambient H N.X).obj L.X :=
  equalizer.ι (preAction H N L) (postAction H N L)

/-- Evaluation of a right `B`-linear internal map. -/
noncomputable def evaluation (L : RightModule B) : carrier H N L ⊗ N.X ⟶ L.X :=
  (inclusion H N L ▷ N.X) ≫ ambientEvaluation H N.X L.X

/-- The unlifted right `A`-action on the relative internal Hom. -/
noncomputable def actToAmbient (L : RightModule B) :
    carrier H N L ⊗ A.X ⟶ (ambient H N.X).obj L.X :=
  ambientHomEquiv H N.X _ _
    ((α_ (carrier H N L) A.X N.X).hom ≫
      (carrier H N L ◁ N.actLeft) ≫ evaluation H N L)

/-- Currying a map out of the balanced tensor product before imposing `B`-linearity. -/
noncomputable def curryToAmbient (M : RightModule A) (L : RightModule B)
    (f : (tensorWith N).obj M ⟶ L) : M.X ⟶ (ambient H N.X).obj L.X :=
  ambientHomEquiv H N.X _ _
    (coequalizer.π (M.actRight ▷ N.X)
      ((α_ M.X A.X N.X).hom ≫ (M.X ◁ N.actLeft)) ≫ f.hom)

end InternalHom

namespace InternalHom

variable (H : RightInternalHom C) (M : RightModule A) (N : Bimod A B)

end InternalHom

end CategoryTheory.Bimod

end
