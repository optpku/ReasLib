/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Cancellation of universal closedness

If a composite morphism of algebraic spaces is universally closed and the second
factor is separated, then the first factor is universally closed.
If instead the first factor is surjective, then the second factor is universally
closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace UniversallyClosed

end UniversallyClosed

end AlgebraicGeometry.AlgebraicSpace
