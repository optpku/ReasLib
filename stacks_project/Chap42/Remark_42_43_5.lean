/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Endomorphism

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

universe u

/- Remark 42.43.5 (1): A weighted-homogeneous polynomial in the rank and Chern
classes of a finite locally free module determines a class of the corresponding
degree. -/

/- Remark 42.43.5 (2): For a finite locally free module `E`, the second Chern
class of its endomorphism module `E ⊗ Scheme.Modules.dual E` is obtained by
evaluating `2 * r * c₂ - (r - 1) * c₁ ^ 2`. -/

