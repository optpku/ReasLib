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

/-!
# Traces for filtered finite projective modules

This module re-exports the functors for filtration stages, quotients by a stage,
and associated graded objects, along with the finite projectivity results for
filtered modules. It also re-exports the trace of an endomorphism of a finite
projective left module with values in the additive commutator quotient of the
base ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DecreasingFilteredObject ModuleCat Ring
open DecreasingFilteredObject.Finite
open scoped DecreasingFilteredObject.Finite Ring ZeroObject

noncomputable section

universe u v

namespace CategoryTheory.DecreasingFilteredObject.Finite

variable {Λ : Type u} [Ring Λ]
variable (P : Filᶠ(ModuleCat.{v} Λ)) [IsFilteredFiniteProjective P.obj]

end CategoryTheory.DecreasingFilteredObject.Finite
