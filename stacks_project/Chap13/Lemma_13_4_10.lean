/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Pretriangulated.Triangle.Biproduct
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.4.10

The reusable owner is CategoryTheory.Pretriangulated.biproductTriangle.
Mathlib's binaryBiproductTriangle is a different split triangle on two
objects; this item concerns the objectwise biproduct of arbitrary triangles.
-/

/- Lemma 13.4.10 (Stacks 05QS): an objectwise binary biproduct triangle is
distinguished if and only if its two summands are distinguished. -/

#check @CategoryTheory.Pretriangulated.biproductTriangle

