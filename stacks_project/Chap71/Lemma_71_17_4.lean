/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.ExceptionalDivisor

/-!
# Lemma 71.17.4

Closed subspaces correspond to quasi-coherent ideal sheaves through
`ClosedSubspace.idealSheaf` and `ClosedSubspace.ofQuasiCoherentIdeal`.
Thus the ideal-sheaf formulation below applies to every closed center; its exceptional
subspace is the inverse image of that center under the actual Rees blowup.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.17.4: a blowup is an isomorphism off its center, its exceptional divisor is
 effective Cartier, and its negative first twist is canonically the associated divisor sheaf. -/

