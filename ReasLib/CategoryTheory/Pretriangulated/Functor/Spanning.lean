/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Functors between pretriangulated categories

This module re-exports results on adjoints of triangulated functors and compatibility of
adjunctions with shifts. It also re-exports shifted morphisms from an object to a shift of
another object, together with their composition, and the theory of full and faithful
functors, which induce bijections on hom-sets when they are both full and faithful.
-/

@[expose] public section

open CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasZeroObject C] [HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable [∀ i : ℤ, (shiftFunctor C i).Additive]
variable [∀ i : ℤ, (shiftFunctor D i).Additive]
variable [Pretriangulated C] [Pretriangulated D]

end CategoryTheory.Functor
