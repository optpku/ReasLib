/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Purity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Purity and relative flatness of modules on algebraic spaces

This module re-exports purity of finite type quasi-coherent modules along fibers
and base-change results for relatively flat quasi-coherent modules. The latter
cover preservation of relative flatness under arbitrary base change and its
reflection at a point under a base morphism flat at the image point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.IsPureAlong

end AlgebraicGeometry.AlgebraicSpace.Modules.IsPureAlong

namespace AlgebraicGeometry.AlgebraicSpace.Modules.IsPureOver

end AlgebraicGeometry.AlgebraicSpace.Modules.IsPureOver
