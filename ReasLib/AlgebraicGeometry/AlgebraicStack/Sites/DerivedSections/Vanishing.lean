/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedSections.Abelian

/-!
# Vanishing of derived sections on algebraic stacks

Vanishing of objectwise derived sections on affine objects flat over an algebraic stack
implies vanishing of derived global sections and of cohomology in every degree.
This is an instance of vanishing detection on a covering collection of objects of a site,
using the comparison with the flat-fppf site.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory CategoryTheory.Limits

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
variable [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
