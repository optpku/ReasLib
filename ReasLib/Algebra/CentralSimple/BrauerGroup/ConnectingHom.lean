/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.Algebra.CentralSimple.GaloisDescent
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group

@[expose] public section

universe u v

open scoped MatrixGroups

namespace BrauerGroup

variable (K : Type u) (Ksep : Type v) [Field K] [Field Ksep]
variable [Algebra K Ksep] [IsSepClosure K Ksep]

end BrauerGroup

end
