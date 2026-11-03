/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.Factorization

/-!
# Factorization through closed immersions of algebraic stacks

Morphisms from reduced algebraic stacks factor through closed immersions exactly
when their images on points lie in the range of the closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom.ClosedImmersion

end AlgebraicGeometry.Groupoids.Hom.ClosedImmersion
