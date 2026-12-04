/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth

/-!
# Serre's depth condition for coherent modules

This module re-exports stalkwise depth for coherent modules on locally
Noetherian schemes, including Serre's condition `(S_k)`. The condition
compares the depth of each stalk with the smaller of `k` and its dimension.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules
