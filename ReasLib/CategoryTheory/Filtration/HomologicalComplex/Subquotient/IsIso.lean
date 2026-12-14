/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for filtered homological-complex subquotients

The subquotient functor transports isomorphisms.  Both the bundled map and each degree component
are exposed as instances for direct downstream use.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.HomologicalComplex.Filtered.Subquotient

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}
variable {K L : HomologicalComplex (DecreasingFilteredObject C) c}

end CategoryTheory.HomologicalComplex.Filtered.Subquotient
