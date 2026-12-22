/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Modification
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# The induced self 2-fibre-product map of a morphism of thickenings

A morphism of thickenings of algebraic stacks induces a thickening of the
chosen self 2-fibre products, and the canonical square of relative diagonals
is a 2-fibre-product square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening.diagonalSquare

variable {S : Scheme.{u}} {X X' Y Y' : GroupoidsOver S}
variable {i : X ⟶ X'} {j : Y ⟶ Y'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}

section DiagonalComparison

-- The public comparison is assembled from private universal-lift presentations.
-- This scoped module-visibility setting preserves that implementation boundary.
set_option backward.privateInPublic true

namespace Implementation

/-- The cone over `f', f'` with apex `X` and both legs equal to `i`. -/
private abbrev commonCone (i : X ⟶ X') (f' : X' ⟶ Y') : PseudoPullbackCone f' f' where
  pt := X
  fst := i
  snd := i
  iso := Iso.refl (i ≫ f')

end Implementation

end DiagonalComparison

end AlgebraicGeometry.AlgebraicStack.IsThickening.diagonalSquare

namespace AlgebraicGeometry.AlgebraicStack.IsThickening.Hom

variable {S : Scheme.{u}} {X X' Y Y' : GroupoidsOver S}

variable {i : X ⟶ X'} {j : Y ⟶ Y'}  
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}

end AlgebraicGeometry.AlgebraicStack.IsThickening.Hom
