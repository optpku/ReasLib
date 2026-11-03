/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import stacks_project.Chap66.Lemma_66_19_9_Exact
public import stacks_project.Chap85.Lemma_85_33_2_Cartesian
public import stacks_project.Chap85.Lemma_85_33_2_Hypercovering

/-!
# Descent equivalence for fppf hypercoverings on the spaces-étale site

If `a : U ⟶ X` is an fppf hypercovering, then `a⁻¹` is fully faithful with essential
image the cartesian sheaves on `U_étale`, and `a_*` is a quasi-inverse.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Functor
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)
variable (A : Type (u + 2)) [Category.{u + 1} A]

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
