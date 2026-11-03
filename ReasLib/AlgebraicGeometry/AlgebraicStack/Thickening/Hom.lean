/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening

/-!
# Morphisms of thickenings of algebraic stacks

A morphism of thickenings is a pair of 1-morphisms together with a
2-isomorphism making the square with the two closed immersions 2-commute.
Over an algebraic stack `Z`, the ambient map is additionally a morphism over
`Z` via a 2-isomorphism in the triangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening

namespace Hom

end Hom

namespace HomOver

end HomOver

end AlgebraicGeometry.AlgebraicStack.IsThickening
