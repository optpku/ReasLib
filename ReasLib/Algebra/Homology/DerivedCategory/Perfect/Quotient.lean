/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes over quotient rings

@stack 07LU
@stack 09AS

This leaf owns descent of perfectness across nilpotent quotient thickenings and the two-ideal
gluing criterion for derived quotient base changes.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (search instability): quotient base changes are formed in the
-- standard t-structure on derived categories of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R]

end CategoryTheory
