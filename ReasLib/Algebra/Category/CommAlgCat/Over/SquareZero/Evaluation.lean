/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.Algebra.Category.ModuleCat.LinearLift
public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero.FinitelyGenerated

/-!
# Evaluation of a functor on finitely generated square-zero extensions

The composite `L(M) = F(R[M])`, the induced maps on fibre products of
`R[M]`, and the finite-product hypotheses that produce an `R`-module
structure on each `F(R[M])`.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits ZeroObject
open TrivSqZeroExt

universe u

namespace CategoryTheory.Functor

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable {P : ObjectProperty (Over (CommAlgCat.of S R))}

/-- The composite `Mod^{fg}_R ⥤ Type` sending `M` to `F(R[M])`. -/
def fgEval (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt]
    (F : P.FullSubcategory ⥤ Type u) :
    FGModuleCat.{u} R ⥤ Type u :=
  fgLift P ⋙ F

/-- Evaluation of `fgEval` at `M` is `F(R[M])`. -/
theorem fgEval_obj (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt]
    (F : P.FullSubcategory ⥤ Type u)
    (M : FGModuleCat.{u} R) :
    (fgEval P F).obj M = F.obj ((fgLift P).obj M) := rfl

/-- `fgEval` acts on morphisms by the underlying action of `F`. -/
theorem fgEval_map (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt]
    (F : P.FullSubcategory ⥤ Type u)
    {M N : FGModuleCat.{u} R} (f : M ⟶ N) :
    (fgEval P F).map f = F.map ((fgLift P).map f) := rfl

end CategoryTheory.Functor
