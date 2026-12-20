/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation

/-!
# Cartesian sheaves on simplicial spaces

A sheaf is cartesian when its adjunction-mate comparison along every simplex operator
is an isomorphism. Augmentation inverse image takes values in the full subcategory
of cartesian sheaves.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open Functor
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace CategoryTheory.SimplicialObject

variable (Y : SimplicialObject TopCat.{u})

/-- Left Kan extensions of coefficient-`A` presheaves along opposite open-map functors
of simplex operators of `Y`. -/
class HasOpensMapLeftKanExtension (A : Type (u + 1)) [Category.{u} A] : Prop where
  /-- Each simplex operator of `Y` admits left Kan extension of `A`-valued presheaves. -/
  out : ∀ (m n : ℕ) (φ : ⦋m⦌ ⟶ ⦋n⦌) (P : (Opens (Y.obj (op ⦋m⦌)))ᵒᵖ ⥤ A),
    (Opens.map (Y.map φ.op)).op.HasLeftKanExtension P

/-- The uniform open-map Kan-extension condition supplies left Kan extensions
along each simplex operator. -/
instance instHasLeftKanExtension_opensMap_of_hasOpensMapLeftKanExtension
    (A : Type (u + 1)) [Category.{u} A] [HasOpensMapLeftKanExtension Y A]
    (m n : ℕ) (φ : ⦋m⦌ ⟶ ⦋n⦌) (P : (Opens (Y.obj (op ⦋m⦌)))ᵒᵖ ⥤ A) :
    (Opens.map (Y.map φ.op)).op.HasLeftKanExtension P :=
  HasOpensMapLeftKanExtension.out m n φ P

/-- Open-map left Kan extensions exist for sheaves of sets. -/
instance hasOpensMapLeftKanExtension_type : HasOpensMapLeftKanExtension Y (Type u) where
  out _ _ _ _ := inferInstance

/-- Open-map left Kan extensions exist for abelian sheaves. -/
instance hasOpensMapLeftKanExtension_ab : HasOpensMapLeftKanExtension Y AddCommGrpCat.{u} where
  out _ _ _ _ := inferInstance

section CartesianSheaves

variable (A : Type (u + 1)) [Category.{u} A]
variable [∀ n : ℕ, HasWeakSheafify (Opens.grothendieckTopology (Y.obj (op ⦋n⦌))) A]
variable [HasWeakSheafify (zariskiTopology Y) A]
variable [HasOpensMapLeftKanExtension Y A]

/-- Inverse image `f_φ⁻¹` of sheaves with coefficients in `A` along a simplex operator. -/
def sheafInverseImage {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    Sheaf (Opens.grothendieckTopology (Y.obj (op ⦋m⦌))) A ⥤
      Sheaf (Opens.grothendieckTopology (Y.obj (op ⦋n⦌))) A :=
  (Opens.map (Y.map φ.op)).sheafPullback A
    (Opens.grothendieckTopology (Y.obj (op ⦋m⦌)))
    (Opens.grothendieckTopology (Y.obj (op ⦋n⦌)))

/-- `sheafInverseImage` is sheaf pullback along `Opens.map (Y.map φ.op)`. -/
theorem sheafInverseImage_eq {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    sheafInverseImage Y A φ =
      (Opens.map (Y.map φ.op)).sheafPullback A
        (Opens.grothendieckTopology (Y.obj (op ⦋m⦌)))
        (Opens.grothendieckTopology (Y.obj (op ⦋n⦌))) :=
  rfl

end CartesianSheaves

variable {Y}

end CategoryTheory.SimplicialObject

end
