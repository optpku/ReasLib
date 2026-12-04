/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Geometrically integral fibers

This module re-exports Mathlib's theory of geometrically integral morphisms of schemes. A morphism
is geometrically integral if its pullback along every field-valued point of the target is integral.
The exported results include stability under base change and the characterization by geometric
integrality of the fibers over the residue fields of the target.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped PrimeSpectrum

universe u

namespace Ideal

end Ideal
