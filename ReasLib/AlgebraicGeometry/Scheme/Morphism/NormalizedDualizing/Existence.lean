/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.TwoOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness

/-!
# Gluing tools for normalized dualizing complexes

This module re-exports the normalized dualizing complex API through the
uniqueness module and the derived-module gluing imports for a cover by two
open subsets. The gluing setup concerns compatibility of the restrictions
to the overlap.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplexOnCover

end NormalizedDualizingComplexOnCover
end Hom
end Scheme
end AlgebraicGeometry
