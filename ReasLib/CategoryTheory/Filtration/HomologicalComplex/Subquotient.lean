/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Subquotients of Filtered Homological Complexes

This module constructs the quotient of two comparable filtration stages for a homological
complex of arbitrary shape.  The construction is functorial in the filtered complex.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe w v u

namespace CategoryTheory.HomologicalComplex.Filtered.Subquotient

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

/-- The filtration subquotient `F^p K / F^q K` for comparable stages `p ≤ q`. -/
@[stacks 0BKI "filtered homological-complex subquotient"]
abbrev complex (K : HomologicalComplex (DecreasingFilteredObject C) c) {p q : ℤ}
    (hpq : p ≤ q) : HomologicalComplex C c :=
  cokernel (Stage.comparison K hpq)

end CategoryTheory.HomologicalComplex.Filtered.Subquotient
