/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat

/-!
# Purity and relative flatness

This module re-exports the purity and relative flatness contexts for module
sheaves on schemes. These imports bring together fibrewise purity and the
pointwise and global formulations of flatness over a scheme base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsPureAlong

end AlgebraicGeometry.Scheme.Modules.IsPureAlong

namespace AlgebraicGeometry.Scheme.Modules.IsPureOver

end AlgebraicGeometry.Scheme.Modules.IsPureOver
