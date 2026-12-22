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
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# The diagonal square of a monomorphism of algebraic stacks

For morphisms of algebraic stacks `X ⟶ X' ⟶ Y`, if `X ⟶ X'` is a
monomorphism then the canonical square of relative diagonals over the
induced map of self 2-fibre products is a 2-fibre-product square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace Mono

namespace diagonalSquare

variable {S : Scheme.{u}} {X X' Y : GroupoidsOver S}

/-- The cone over `g, g` with apex `X` and both legs equal to `f`. -/
def commonCone (f : X ⟶ X') (g : X' ⟶ Y) : PseudoPullbackCone g g where
  pt := X
  fst := f
  snd := f
  iso := Iso.refl (f ≫ g)

section

-- The public comparisons expose their concrete private vertexwise implementations.
set_option backward.privateInPublic true

end

end diagonalSquare

end Mono

end AlgebraicGeometry.Groupoids.Hom
