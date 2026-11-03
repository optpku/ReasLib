/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
public import stacks_project.Chap66.Lemma_66_18_3_Site
public import stacks_project.Chap73.Definition_73_4_1_Precoverage

/-!
# Small-to-big étale relocalization of algebraic spaces

The functor `i_f` sends an étale scheme over an algebraic space `Y` to the same
object of `Over X` along a morphism `f : Y ⟶ X`. Inverse image of abelian
sheaves is precomposition with this functor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end
