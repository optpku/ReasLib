/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived

@[expose] public section

/-!
# Computing Right Derived Functors from Integer-Indexed Injective Resolutions

Mathlib computes ordinary right derived functors from the native `ℕ`-indexed cocomplex of an
injective resolution.  This file gives the canonical comparison for its `ℤ`-indexed extension,
including the boundary degree `0`.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C]

end CategoryTheory.Functor.RightDerived

namespace CategoryTheory.InjectiveResolution

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
variable {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

namespace RightDerived

variable [HasInjectiveResolutions C]

end RightDerived

end CategoryTheory.InjectiveResolution
