/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The two parts of the Hom-complex differential

For cochain complexes in any preadditive category, the Hom-complex differential splits into
postcomposition with the target differential and signed precomposition with the source
differential.  This leaf owns those two operations independently of any enrichment or concrete
module category.

@stack 0A8H
-/

@[expose] public section

universe v u

open CategoryTheory

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Cochain

/-- Postcomposition with the target differential raises the degree of a cochain by one. -/
@[stacks 0A8H "postcomposition part of the Hom-complex differential"]
def postDifferential (M N : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain M N n) : Cochain M N (n + 1) :=
  z.comp (Cochain.diff N) rfl

/-- Precomposition with the source differential raises the degree of a cochain by one. -/
@[stacks 0A8H "precomposition part of the Hom-complex differential"]
def preDifferential (M N : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain M N n) : Cochain M N (n + 1) :=
  (Cochain.diff M).comp z (add_comm 1 n)

end Cochain

/- The component and degree-zero component formulas below remain owned by Mathlib; this recall
block makes them visible from the ReasLib Hom-complex differential boundary without introducing
an alias theorem. -/

end CochainComplex.HomComplex
