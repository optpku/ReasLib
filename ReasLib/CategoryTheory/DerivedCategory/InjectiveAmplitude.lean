/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.CochainComplex.Injective.Bounded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective amplitude in a derived category

@stack 0A5S

Injective amplitude is owned here as an isomorphism-stable object property of an arbitrary
derived category.  A witness is a bundled cochain complex whose support bounds and termwise
injectivity are available canonically from its type.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The object property of being represented by a complex of injectives supported in `[a, b]`. -/
@[stacks 0A5S "(2), abstract derived-category form"]
def injectiveAmplitudeIn (a b : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∃ I : CochainComplex.InjectiveIn C a b,
    Nonempty (K ≅ DerivedCategory.Q.obj I.obj)

/-- Object-level spelling of membership in a fixed injective-amplitude interval. -/
abbrev HasInjectiveAmplitudeIn (K : DerivedCategory C) (a b : ℤ) : Prop :=
  injectiveAmplitudeIn (C := C) a b K

/-- The object property of having injective amplitude in some finite interval. -/
@[stacks 0A5S "(1), abstract derived-category form"]
def finiteInjectiveDimension : ObjectProperty (DerivedCategory C) :=
  ⨆ a : ℤ, ⨆ b : ℤ, injectiveAmplitudeIn (C := C) a b

/-- Object-level spelling of membership in the finite-injective-dimension property. -/
abbrev HasFiniteInjectiveDimension (K : DerivedCategory C) : Prop :=
  finiteInjectiveDimension (C := C) K

end CategoryTheory.DerivedCategory
