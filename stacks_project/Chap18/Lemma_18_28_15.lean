/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.SquareZero
import StacksCheckRecall

/-!
# Lemma 18.28.15

Flatness across a square-zero reduction is controlled by flatness of the quotient module and
monicity of the kernel-action map.  The reusable owner packages both defining short exact
sequences and formulates the square-zero condition intrinsically in the monoidal category.
-/

@[expose] public section

/- Lemma 18.28.15 (08M4): the square-zero flatness criterion. -/

/- Reusable reduction data and its standard projections. -/

