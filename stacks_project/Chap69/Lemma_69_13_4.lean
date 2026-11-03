/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Restriction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 69.13.4 (1): on a Noetherian algebraic space, restriction to the complement of
the closed subspace cut out by a quasi-coherent ideal identifies the colimit of
`Hom(I^n G, F)` with `Hom(G|_U, F|_U)`. -/

/- Lemma 69.13.4 (2): the structure-module specialization identifies the ideal-power Hom
colimit with sections `Hom(𝒪_U, F|_U)` on the complement of the closed subspace. -/

