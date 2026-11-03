/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude

/-!
# Injective amplitude of single objects

This file connects the categorical injective dimension of an object in the heart with the
injective amplitude of its image under the canonical single-object functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable [HasDerivedCategory.{w} C]

end CategoryTheory.DerivedCategory
