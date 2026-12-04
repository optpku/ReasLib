/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Thickenings and pseudo-coherent complexes

This module re-exports scheme thickenings, including finite-order thickenings defined
by nilpotent ideal sheaves. It also provides the imports for unbounded derived pullback
of module sheaves and pseudo-coherence on the site of opens of a ringed space.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsFiniteOrderThickening

end AlgebraicGeometry.IsFiniteOrderThickening
