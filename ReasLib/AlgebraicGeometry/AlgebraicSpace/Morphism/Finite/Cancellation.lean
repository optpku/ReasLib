/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Cancellation of finite and integral morphisms against separated postcomposition

If a composite morphism of algebraic spaces is finite (resp. integral) and the
second factor is separated, then the first factor is finite (resp. integral).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsFinite

end IsFinite

namespace IsIntegralHom

end IsIntegralHom

end AlgebraicGeometry.AlgebraicSpace
