/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Compact.FiniteCell
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/-!
# Proposition 22.36.4 (09R3)

An object of the intrinsic derived category of a DGA is compact exactly when it belongs to the
canonical retract closure of the finite-cell objects.
-/

#check @CategoryTheory.ObjectProperty.retractClosure
