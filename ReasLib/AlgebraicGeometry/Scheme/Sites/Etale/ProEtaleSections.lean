/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Glueing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison

/-!
# Formula presheaf for étale-to-pro-étale inverse image

The assignment sending a weakly étale `f : Y ⟶ X` to the global étale
sections of `f_étale⁻¹ F`.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallGlueing
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology (Type (u + 1))]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z),
  ∀ P : Z.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback f).op.HasLeftKanExtension P]

variable {X : Scheme.{u}}

/-- The morphism from a weakly étale `X`-scheme to the identity object of
`Over X`. -/
def etalePullbackGammaOverHom (Y : X.ProEt) :
    (ProEt.forget X).obj Y ⟶ Over.mk (𝟙 X) :=
  Over.homMk Y.hom

/-- Inverse image of sheaves of sets along small étale base change, as a
Glueing pullback from the identity object of `Over X`. -/
abbrev etaleSmallSheafPullback (Y : X.ProEt) :
    Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf Y.left.smallEtaleTopology (Type (u + 1)) :=
  pullback (etalePullbackGammaOverHom Y)

/-- Global sections of the small étale inverse image of `F` on a weakly étale
`X`-scheme. -/
def etalePullbackGammaObj (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (Y : X.ProEt) : Type (u + 1) :=
  ((etaleSmallSheafPullback Y).obj F).obj.obj (op (Etale.globalEtale Y.left))

end AlgebraicGeometry.Scheme
