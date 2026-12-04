/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Injective.Resolution.ExactMap
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Right derived functors and exact functor squares

This module re-exports the construction of right derived functors via injective
resolutions and the comparison machinery for mapping injective resolutions along
exact functors. It also exposes the short-complex tools for expressing homology
of homological complexes and comparing it under functors that preserve homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace CategoryTheory.Functor.RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasInjectiveResolutions A']
variable {B' : Type u₄} [Category.{v₄} B'] [Abelian B']
variable (F : A ⥤ B) (G : A' ⥤ B') [F.Additive] [G.Additive]
variable (L : A ⥤ A') (T : B ⥤ B') [L.Additive] [T.Additive]
variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable [PreservesFiniteLimits T] [PreservesFiniteColimits T]
variable (α : F ⋙ T ⟶ L ⋙ G) (degree : ℕ)

end CategoryTheory.Functor.RightDerived
