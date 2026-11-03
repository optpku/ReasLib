/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.ClosedImmersion

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Proposition 58.32.4: a closed immersion of connected affine schemes over `𝔽ₚ` induces an
injective map `π₁(Z, z̄) → π₁(X, z̄)` at every geometric point of `Z`. -/

