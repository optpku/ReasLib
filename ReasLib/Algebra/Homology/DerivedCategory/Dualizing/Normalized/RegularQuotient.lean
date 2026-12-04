/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FiniteLocal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.LocalRing.Quotient

/-!
# Normalized dualizing complexes and quotients by regular elements

This module re-exports finite local coextension for normalized dualizing
complexes together with the APIs for principal ideals and local quotients.
These imports provide the setting for passing to the quotient by a regular
element in the maximal ideal.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
