/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import ReasLib.LinearAlgebra.SymmetricAlgebra.BaseChange
public import ReasLib.LinearAlgebra.TensorAlgebra.BaseChange
import StacksCheckRecall

/-!
# Localization of tensor, symmetric, and exterior algebras

@stack 0C6F

The shared owners are stated for an arbitrary `IsBaseChange`; this file specializes them to the
canonical localized-module model.
-/

@[expose] public section

open scoped TensorProduct

universe u v

section Semiring

variable {R : Type u} [CommSemiring R]
variable (S : Submonoid R)
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Semiring

section Ring

variable {R : Type u} [CommRing R]
variable (S : Submonoid R)
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ring
