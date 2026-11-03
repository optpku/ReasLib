/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Torsion

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj AbelianVariety

universe u

/- Lemma 39.9.10: For an abelian variety `A` over a field of prime characteristic `p`,
the fibre of multiplication by `p` over the identity point has at most `p ^ dimension A`
distinct points. -/

