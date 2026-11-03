/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

/- Definition 31.14.1 (1): for an effective Cartier divisor `D` on `X`, the associated sheaf
`𝒪_X(D)` is the internal-Hom dual of its ideal sheaf. -/

/- Definition 31.14.1 (2): the canonical section of `𝒪_X(D)` corresponds to the inclusion of
the ideal sheaf of `D` into the structure sheaf. -/

/- Definition 31.14.1 (3): the negative-divisor sheaf `𝒪_X(-D)` is the ideal sheaf of `D`. -/

/- Definition 31.14.1 (4): for effective Cartier divisors `D` and `D'`, the difference sheaf
`𝒪_X(D-D')` is `𝒪_X(D) ⊗ 𝒪_X(-D')`. -/

/- Evaluation of an invertible ideal sheaf against its associated sheaf is an isomorphism. -/

/- The sheaf associated to an invertible ideal sheaf is invertible. -/

