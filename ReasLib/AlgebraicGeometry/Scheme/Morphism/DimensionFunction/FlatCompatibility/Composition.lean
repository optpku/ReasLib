/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility

/-!
# Compatibility of dimension functions for flat morphisms

This module reexports the compatibility predicate for a flat morphism between
universally catenary schemes. At each generic point of a fibre, the source
dimension function must equal the base dimension function at the point under
that fibre plus a fixed integer shift.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsDimensionFunctionCompatible

end AlgebraicGeometry.Scheme.Hom.IsDimensionFunctionCompatible
