/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.CompleteIntersection56.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.ProjectiveSpace.CompleteIntersection56

noncomputable section

universe u

/- Exercise 111.52.7 (1): if `C ⊂ P^3_k` is a type (5, 6) complete-intersection curve
with closed immersion `i`, then `χ(C, i^* O_{P^3}(n)) = 30 * n - 105` for every `n : ℤ`. -/

/- Exercise 111.52.7 (2): if `C ⊂ P^3_k` is a type (5, 6) complete-intersection curve,
then `dim_k H^1(C, O_C) = 106`. -/

