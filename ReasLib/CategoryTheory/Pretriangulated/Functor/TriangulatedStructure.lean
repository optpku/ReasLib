/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangulated Structure on a Functor

Mathlib's `Functor.IsTriangulated` is a typeclass because it is used to form
the triangle-level action of a functor. This leaf provides Prop-valued views
when a theorem must assert that some, not canonically chosen, shift comparison
makes a functor triangulated.
-/

open CategoryTheory

universe v u
universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type v} [Category C] [Category D]
  [HasShift C ℤ] [HasShift D ℤ]
  [Limits.HasZeroObject C] [Limits.HasZeroObject D]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A specified shift comparison makes `F` a triangulated functor. This is
the explicit-parameter form of Mathlib's typeclass `Functor.IsTriangulated`. -/
@[stacks 014W]
def IsTriangulatedWith (F : C ⥤ D) (h : F.CommShift ℤ) : Prop :=
  @Functor.IsTriangulated C D _ _ _ _ F h _ _ _ _ _ _ _ _

/-- A functor admits a shift comparison making it triangulated. Unlike a
global instance, this Prop does not choose noncanonical `CommShift` data. -/
@[stacks 014W]
def HasTriangulatedStructure (F : C ⥤ D) : Prop :=
  ∃ h : F.CommShift ℤ, F.IsTriangulatedWith h

section Precomposition

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C₃ ℤ]
  [Limits.HasZeroObject C₁] [Limits.HasZeroObject C₂] [Limits.HasZeroObject C₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [∀ n : ℤ, (shiftFunctor C₃ n).Additive]
  [Pretriangulated C₁] [Pretriangulated C₂] [Pretriangulated C₃]

end Precomposition

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C : Type u} {D : Type v} [Category C] [Category D]
  [HasShift C ℤ] [HasShift D ℤ]
  [Limits.HasZeroObject C] [Limits.HasZeroObject D]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F : C ⥤ D} {G : D ⥤ C}

end CategoryTheory.Adjunction
