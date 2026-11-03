/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.ZeroScheme.AssociatedSheaf
import StacksCheckRecall

/-!
# Lemma 71.7.8

The canonical section of `𝒪_X(D)` is regular, a regular section of an invertible
sheaf determines a unique isomorphism from `𝒪_X(Z(s))`, and these constructions
are mutually inverse on ideal sheaves. The ideal identity expresses recovery of
the divisor up to isomorphism over `X`. For a regular section, `zeroScheme` is
effective Cartier by the imported regular-section criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.7.8: the canonical section of an effective Cartier divisor is
regular, and regular sections recover their sheaves and divisor ideals. -/

