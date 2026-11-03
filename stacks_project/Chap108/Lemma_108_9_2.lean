/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative.Separation
import StacksCheckRecall

/-! # The quasi-compact relative Picard diagonal -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

/- Lemma 108.9.2: the diagonal of the relative Picard functor over the base is
 a quasi-compact immersion under flatness, finite presentation, properness,
 and universal preservation of the structure sheaf. -/

