/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension.Derived
import StacksCheckRecall

/-! # Equivalence of coefficient pushout under the derived-coherator criterion -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 91.14.3. On a quasi-compact and quasi-separated algebraic space, pushout along
an arbitrary module map is an equivalence if its derived-coherator image is invertible. -/

