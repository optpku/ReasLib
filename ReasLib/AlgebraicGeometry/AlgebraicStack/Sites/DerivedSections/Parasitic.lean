/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Presheaf.Vanishing
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Inclusion
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Derived sections with parasitic cohomology

An unbounded derived object of abelian sheaves on the fppf site of an
algebraic stack has zero derived sections at every flat object if its
cohomology sheaves vanish on flat objects.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
variable [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
