/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineRingedComparison
import StacksCheckRecall

/-!
# Restriction to associated affine ringed sites

Restriction of the canonical structure sheaf to the associated affine site
extends the affine comparison to an equivalence of ringed topoi.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- 96.24.3.1: restriction of the canonical structure sheaf to the associated
affine site extends the special cocontinuous comparison to an equivalence
of ringed topoi for every standard topology. -/

