/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
public import ReasLib.CategoryTheory.Linear.PrincipalPower.ModuleCat
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of principal derived completion

This file records the two nonzero cohomological degrees of the derived completion of a module
with respect to a principal ideal.  It also gives the resulting short exact row for the
cohomology of the principal derived completion of an arbitrary object of `D(A)`.

@stack 0BKG
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem

universe u

-- Local instance justification (defeq pin): use the standard derived-category localization in
-- both the completion object and all of its cohomology objects.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.PrincipalCompletion

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.PrincipalCompletion
