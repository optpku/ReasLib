/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.NatTrans.IsIso
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizing Generators

This module records the generation hypothesis used to extend a property from a
family of objects to an entire pretriangulated category.  Unlike orthogonal or
weak generation, localizing generation explicitly controls properties closed
under retracts, distinguished triangles, and arbitrary coproducts.
-/

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object property is localizing when it is stable under retracts and distinguished
triangles and is closed under arbitrary coproducts. The closure witnesses are bundled as an
explicit proposition rather than installed as argument-dependent local instances. -/
@[stacks 0BZ3 "localizing object property"]
def IsLocalizing (P : ObjectProperty C) : Prop :=
  P.IsStableUnderRetracts ∧ P.IsTriangulated ∧
    ∀ I : Type (max u v), P.IsClosedUnderColimitsOfShape (Discrete I)

/-- The least localizing object property containing `P`, characterized by its elimination rule
against every localizing object property containing `P`. -/
@[stacks 0BZ5 "localizing closure of an object property"]
def localizingClosure (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Q : ObjectProperty C, P ≤ Q → Q.IsLocalizing → Q X

/-- An object property is a localizing generator when its localizing closure is the whole
category. -/
@[stacks 09R9 "localizing generation hypothesis"]
def IsLocalizingGenerator (P : ObjectProperty C) : Prop :=
  P.localizingClosure = ⊤

namespace IsLocalizingGenerator

variable {P Q : ObjectProperty C}

end IsLocalizingGenerator

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

variable {C : Type u} {D : Type*} [Category.{v} C] [Category D]
variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {F G : C ⥤ D} (α : F ⟶ G)

end CategoryTheory.NatTrans
