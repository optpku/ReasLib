/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable

/-!
# Algebraic stacks in the Hom-universe of `CohStack.toGroupoids`

An algebraic stack in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
is a stack in groupoids whose diagonal is representable by algebraic spaces and
which admits a smooth surjective scheme atlas.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- A scheme over `S` determines an object of the lifted slice of `𝟙 S`. -/
private def identitySliceObj {S : Scheme.{u}} (U : Over S) :
    ULiftHom.{u + 1} (Over (Over.mk (𝟙 S))) :=
  ULiftHom.objUp.{u + 1, u + 1}
    (Over.mk (Over.homMk U.hom (Category.comp_id U.hom)))

namespace AlgebraicStack

end AlgebraicStack

end AlgebraicGeometry.AlgebraicSpace.CohStack
