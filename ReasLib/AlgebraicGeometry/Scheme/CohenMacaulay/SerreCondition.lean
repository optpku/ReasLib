/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Depth

/-!
# Cohen-Macaulay schemes and Serre conditions

This module re-exports the affine-local definition of Cohen-Macaulay schemes
and the stalkwise definitions of depth and Serre's condition `(S_k)`.
For a locally Noetherian scheme, `(S_k)` requires the depth of each local ring
to be at least the minimum of `k` and its dimension.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
