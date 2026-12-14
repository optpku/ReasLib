/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Perfect
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteProjective.Trace
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Trace

/-!
# Trace additivity for filtered-perfect derived objects

The underlying perfect-complex trace is the finitely supported sum of the
associated-graded traces in the additive commutator quotient.
-/

@[expose] public section

open CategoryTheory
open DecreasingFilteredObject
open scoped DecreasingFilteredObject.Finite Ring

noncomputable section

universe u

namespace CategoryTheory.DecreasingFilteredObject
namespace FiniteDerived
namespace IsPerfect

variable {Λ : Type u} [Ring Λ]
variable [HasDerivedCategory (GradedObject ℤ (ModuleCat.{u} Λ))]
variable {K : Quotient.Category (ModuleCat.{u} Λ)}

end IsPerfect
end FiniteDerived
end CategoryTheory.DecreasingFilteredObject
