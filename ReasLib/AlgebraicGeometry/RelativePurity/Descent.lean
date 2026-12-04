/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativePurity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Relative purity and flat morphisms

This module re-exports relative purity for scheme modules, including purity along a
subscheme and universal purity. It also re-exports pointwise flatness of scheme
morphisms and the morphism property of being both flat and surjective.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules.IsPureAlong

end Scheme.Modules.IsPureAlong

namespace Scheme.Modules.IsUniversallyPureAlong

end Scheme.Modules.IsUniversallyPureAlong
end AlgebraicGeometry
