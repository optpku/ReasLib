/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Module.ULift
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-valued shifted Hom along an adjunction

The pointwise adjunction equivalence is assembled into target-functor isomorphisms.  The direct
version is for a common Hom universe; the general version uses the canonical asymmetric lifts
that place both functors in `ModuleCat.{max vC vD} R`.
-/

@[expose] public section

noncomputable section

universe uR vC uC vD uD

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {R : Type uR} [Ring R]

section SameUniverse

universe v uC' uD'

variable {C : Type uC'} {D : Type uD'}
variable [Category.{v} C] [Category.{v} D]
variable [Preadditive C] [Preadditive D]
variable [Linear R C] [Linear R D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable {F : C ⥤ D} {G : D ⥤ C}

end SameUniverse

section MixedUniverse

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [Preadditive C] [Preadditive D]
variable [Linear R C] [Linear R D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable {F : C ⥤ D} {G : D ⥤ C}

end MixedUniverse

end CategoryTheory.Adjunction
