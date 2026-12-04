/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing

/-!
# Open covers for normalized dualizing complexes

This module re-exports the finite separated open cover used in the setup for
normalized dualizing complexes. Each member of the cover is an open subscheme
whose composite map to the base is separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplexOnCover

end NormalizedDualizingComplexOnCover
end Hom
end Scheme
end AlgebraicGeometry
