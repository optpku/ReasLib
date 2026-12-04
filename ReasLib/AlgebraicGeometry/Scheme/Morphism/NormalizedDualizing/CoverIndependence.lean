/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness

/-!
# Normalized dualizing complexes on covers

This module re-exports the normalized dualizing complex API through the
uniqueness module, providing a common import for comparisons between choices
of cover.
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
