/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Principal.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Category
public import ReasLib.AlgebraicGeometry.GroupScheme.AlgebraicSpace
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Viewing fppf torsors as principal homogeneous spaces

The comparison 1-morphism of stacks sending an fppf `G_U`-torsor to the same
object viewed as a principal homogeneous `G`-space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupAlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

end AlgebraicGeometry.GroupAlgebraicSpace

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} (G : GroupScheme S)

end AlgebraicGeometry.GroupScheme
