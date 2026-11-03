/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.37.1 (09S6): a quasi-isomorphism of differential graded algebras induces an
`R`-linear triangulated equivalence between the canonical derived categories of right
differential graded modules, with derived restriction of scalars as inverse. -/

section

variable {R : Type u} [CommRing R] {A B : CochainDGAlgebra.{u, v} R}
variable (g : CochainDGAlgebra.Hom A B)

end
