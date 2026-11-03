/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.PseudoCoherent

/-!
# Cancellation of pseudo-coherence against pseudo-coherent postcomposition

If a composite morphism of algebraic spaces is pseudo-coherent and the second
factor is pseudo-coherent, then the first factor is pseudo-coherent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace PseudoCoherent

end PseudoCoherent

end AlgebraicGeometry.AlgebraicSpace
