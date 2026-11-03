/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Evaluation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.Fibered.CategoryHomology

/-!
# Standard-resolution computation of derived projection lower shriek

The standard polynomial affine resolution is pointlike in each fibre. Evaluation
computes fibre homology naturally on the Zariski site, and its sheafified complex
represents the total left derived functor of projection lower shriek.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits AlgebraicTopology
open HomologicalComplex FiberedCategoryOver.FiberHomology Functor.LeftDerived
open scoped AlgebraicGeometry Simplicial

noncomputable section

universe u w qS qT

namespace AlgebraicGeometry.Scheme.CotangentSite

end AlgebraicGeometry.Scheme.CotangentSite
