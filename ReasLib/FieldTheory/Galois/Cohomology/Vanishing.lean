/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.Cohomology.Coefficients
public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants

/-!
# Background for vanishing in Galois cohomology

This module re-exports the discrete Galois module of units of a separable closure,
viewed additively over `ℤ`. It also gathers the general coefficient-category
definitions and the right derived functors of invariants for discrete continuous
actions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action ModuleCat

universe u

namespace GaloisCohomology

variable (K Ksep : Type u) [Field K] [Field Ksep]
  [Algebra K Ksep] [IsSepClosure K Ksep]

end GaloisCohomology
