/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero.TangentSpace
public import ReasLib.Algebra.Category.FGModuleCat.Tensor

/-!
# Tensor comparison for square-zero evaluations

Over a field, the value of a set-valued functor on a finite-dimensional
square-zero extension is canonically the tensor product of its tangent space
with the defining vector space.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open TrivSqZeroExt
open FGModuleCat
open scoped TensorProduct

universe u

namespace CategoryTheory.Functor

variable {S K : Type u} [CommRing S] [Field K] [Algebra S K]
variable {P : ObjectProperty (Over (CommAlgCat.of S K))}
variable [P.IsClosedUnderIsomorphisms] [P.ContainsFGTrivSqZeroExt]
variable {F : P.FullSubcategory ⥤ Type u}

variable (F) (V : FGModuleCat.{u} K)

end CategoryTheory.Functor
