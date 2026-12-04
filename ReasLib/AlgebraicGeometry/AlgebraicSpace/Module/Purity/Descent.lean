/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Purity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat

/-!
# Purity and flat descent for modules on algebraic spaces

This module brings together purity of a finite type quasi-coherent module along
a fiber and its universal version, which requires purity after base change.
It also re-exports flatness criteria for morphisms of algebraic spaces, including
tests on scheme base changes and on étale presentations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules
namespace IsPureAlong

end IsPureAlong

namespace IsUniversallyPureAlong

end IsUniversallyPureAlong
end AlgebraicGeometry.AlgebraicSpace.Modules
