/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# Morphisms of thickenings of algebraic spaces

Bundled thickenings of algebraic spaces over a scheme `S` are arrows whose
structural morphism is a thickening. Morphisms of thickenings are commutative
squares, and thickenings over an algebraic space `B` are the same arrows in
the over category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Thickening

namespace Hom

end Hom

namespace Over

end Over

end Thickening

end AlgebraicGeometry.AlgebraicSpace
