/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Simplicial.HomComplex
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Comparison

/-!
# Canonical comparison of internal-Hom and Čech complexes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.GrothendieckTopology.SemiRepresentableLocalization
open FormalCoproduct
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))
variable [HasWeakSheafify J AddCommGrpCat.{max w u v}]
variable [∀ n : SimplexCategory,
    ∀ P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v},
      (forget (K.obj (op n))).op.HasPointwiseRightKanExtension P]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    ∀ P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v},
      (overMap (K.map φ.op)).op.HasPointwiseRightKanExtension P]

set_option backward.privateInPublic true in
/-- The sheafification unit of the free abelian presheaf on `F(K_n)`, evaluated at `V`. -/
private def homToCech_toSheafify (n : ℕ) (V : Cᵒᵖ) :
    (FreeAbelianPresheaf.obj ((simplicialPresheafULift K).obj (op ⦋n⦌))).obj V ⟶
      ((freeAbelianComplex J K).X n).obj.obj V :=
  ((sheafificationAdjunction J AddCommGrpCat.{max w u v}).unit.app
      (FreeAbelianPresheaf.obj ((simplicialPresheafULift K).obj (op ⦋n⦌)))).app V

set_option backward.privateInPublic true in
/-- Canonical generator of `F(K_n)` at the source of a localization object `U`. -/
private def homToCech_generator (n : ℕ) (U : OverSite (K.obj (op ⦋n⦌))) :
    ((simplicialPresheafULift K).obj (op ⦋n⦌)).obj
      (op ((forget (K.obj (op ⦋n⦌))).obj U)) :=
  ULift.up
    (toPresheafObjMk (K.obj (op ⦋n⦌))
      (op ((forget (K.obj (op ⦋n⦌))).obj U)) U.1 U.2.hom)

set_option backward.privateInPublic true in
/-- Image of `homToCech_generator` in the free abelian sheaf `Z_{F(K_n)}`. -/
private def homToCech_generatorFree (n : ℕ) (U : OverSite (K.obj (op ⦋n⦌))) :
    (CategoryTheory.forget AddCommGrpCat.{max w u v}).obj
      (((freeAbelianComplex J K).X n).obj.obj
        (op ((forget (K.obj (op ⦋n⦌))).obj U))) :=
  (CategoryTheory.forget AddCommGrpCat.{max w u v}).map
      (homToCech_toSheafify J K n
        (op ((forget (K.obj (op ⦋n⦌))).obj U)))
    (FreeAbelianGroup.of (homToCech_generator K n U))

end CategoryTheory.SemiRepresentableFamily
