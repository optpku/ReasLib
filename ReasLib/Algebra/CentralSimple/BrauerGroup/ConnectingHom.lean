/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.Algebra.CentralSimple.GaloisDescent
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group

/-!
# Brauer groups and Galois cohomology coefficients

This module re-exports the Brauer group of a field and the discrete module of
separable-closure units for its absolute Galois group. The Brauer group operation
comes from tensor product of central simple algebras, with inverse given by the
opposite algebra. The action on the units comes from field automorphisms.
-/

@[expose] public section

universe u v

open scoped MatrixGroups

namespace BrauerGroup

variable (K : Type u) (Ksep : Type v) [Field K] [Field Ksep]
variable [Algebra K Ksep] [IsSepClosure K Ksep]

end BrauerGroup

end
