/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Support
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.Trace
public import ReasLib.CategoryTheory.Filtration.Trace

/-!
# Trace additivity for filtered finite-projective complexes

Alternating traces decompose into the finitely supported sum of associated-graded traces.
-/

@[expose] public section

open CategoryTheory
open DecreasingFilteredObject
open scoped DecreasingFilteredObject.Finite Ring

noncomputable section

universe u

namespace CochainComplex.IsBoundedFilteredFiniteProjective

open DecreasingFilteredObject.Finite

variable {Λ : Type u} [Ring Λ]
variable {P : CochainComplex (Filᶠ(ModuleCat.{u} Λ)) ℤ}
variable [IsBoundedFilteredFiniteProjective P]

end CochainComplex.IsBoundedFilteredFiniteProjective

