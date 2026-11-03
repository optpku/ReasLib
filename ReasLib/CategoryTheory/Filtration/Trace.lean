/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Support
public import Mathlib.Data.Int.Interval
public import ReasLib.CategoryTheory.Filtration.Functors
public import ReasLib.CategoryTheory.Filtration.FiniteProjective
public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient.FiniteProjective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory CategoryTheory.Limits FilteredObject ModuleCat Ring
open FilteredObject.Finite
open scoped FilteredObject.Finite Ring ZeroObject

noncomputable section

universe u v

namespace CategoryTheory.FilteredObject.Finite

variable {Λ : Type u} [Ring Λ]
variable (P : Filᶠ(ModuleCat.{v} Λ)) [IsFilteredFiniteProjective P.obj]

end CategoryTheory.FilteredObject.Finite
