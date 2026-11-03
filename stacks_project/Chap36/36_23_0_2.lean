/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

universe u

/- 36.23.0.2: the canonical morphism
`RΓ(X, K) ⊗ᴸ_A RΓ(Y, M) ⟶ RΓ(X ×_S Y, Lp⁺K ⊗ᴸ Lq⁺M)` in `D(A)`, where
`A = Γ(S, ⊤)`, obtained by applying derived global sections to the scheme-level
Künneth morphism after the canonical tensor comparison. -/

