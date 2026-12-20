/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Hom
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian

/-!
# Free abelian and internal-Hom complexes of simplicial families
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))
variable [HasWeakSheafify J AddCommGrpCat.{max w u v}]

/-- Universe-aligned simplicial presheaf `F(K)` of a simplicial family. -/
def simplicialPresheafULift :
    SimplicialObject (Cᵒᵖ ⥤ Type (max w u v)) :=
  K ⋙ FormalCoproduct.toPresheaf ⋙
    (Functor.whiskeringRight Cᵒᵖ (Type (max w v)) (Type (max w u v))).obj
      CategoryTheory.uliftFunctor.{u, max w v}

/-- The simplicial abelian sheaf obtained by freely abelianizing `F(K)` degreewise. -/
def freeAbelianSimplicial :
    SimplicialObject (Sheaf J AddCommGrpCat.{max w u v}) :=
  simplicialPresheafULift K ⋙ J.freeAbelianSheafFunctor

/-- The alternating-face chain complex of the degreewise free abelian sheaves. -/
def freeAbelianComplex :
    ChainComplex (Sheaf J AddCommGrpCat.{max w u v}) ℕ :=
  (alternatingFaceMapComplex (Sheaf J AddCommGrpCat.{max w u v})).obj
    (freeAbelianSimplicial J K)

/-- Degree `n` of `freeAbelianComplex` is the free abelian sheaf on the universe-lift of
`F(K_n)`. -/
theorem freeAbelianComplex_X (n : ℕ) :
    (freeAbelianComplex J K).X n =
      J.freeAbelianSheaf ((simplicialPresheafULift K).obj (op ⦋n⦌)) :=
  rfl

end CategoryTheory.SemiRepresentableFamily
