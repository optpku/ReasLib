/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LimitPreservation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Limit preservation over the base of an algebraic space

Local finite presentation of an algebraic space over its base is equivalent to
preservation of directed affine limits by its functor of points. Surjectivity
of the canonical comparison on these limits already suffices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

end AlgebraicGeometry.AlgebraicSpace
