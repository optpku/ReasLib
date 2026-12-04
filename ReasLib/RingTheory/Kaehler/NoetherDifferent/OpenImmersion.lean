/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
import ReasLib.Algebra.Module.Torsion.BaseChange
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# Open immersions and the Noether different

This module re-exports Mathlib's theory of open immersions of schemes alongside
the Noether different of a commutative algebra. The Noether different is the
image of the annihilator of the diagonal ideal under multiplication from the
tensor square to the algebra.
-/

@[expose] public section

open AlgebraicGeometry

universe u v

namespace KaehlerDifferential

end KaehlerDifferential
