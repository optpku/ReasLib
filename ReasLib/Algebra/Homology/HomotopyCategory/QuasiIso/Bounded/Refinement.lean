/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.EventualHomology
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Final
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Refining quasi-isomorphisms by one-sided bounded complexes

The inclusions `K⁺(A) ⥤ K(A)` and `K⁻(A) ⥤ K(A)` have different directional refinement
properties.  Lower truncation gives target refinements for the first inclusion, while upper
truncation gives source refinements for the second.  Registering precisely these two properties
makes the induced denominator and localization-comma functors final or initial automatically.
-/

@[expose] public section

open ComplexShape

universe v u

namespace CategoryTheory.HomotopyCategory.Plus.Ambient

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The localizer morphism from bounded-below homotopy complexes to the ambient homotopy
category.  The `Ambient` namespace distinguishes it from Mathlib's injective-object localizer
morphism. -/
@[stacks 05RV "bounded-below ambient localizer morphism"]
abbrev localizerMorphism :
    LocalizerMorphism (HomotopyCategory.Plus.quasiIso A)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
  fullSubcategoryLocalizerMorphism (HomotopyCategory.plus A)
    (HomotopyCategory.quasiIso A (up ℤ))

variable (X : HomotopyCategory.Plus A)

end CategoryTheory.HomotopyCategory.Plus.Ambient

namespace CategoryTheory.HomotopyCategory.Minus.Ambient

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The localizer morphism from bounded-above homotopy complexes to the ambient homotopy
category. -/
@[stacks 05RV "bounded-above ambient localizer morphism"]
abbrev localizerMorphism :
    LocalizerMorphism (HomotopyCategory.Minus.quasiIso A)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
  fullSubcategoryLocalizerMorphism (HomotopyCategory.minus A)
    (HomotopyCategory.quasiIso A (up ℤ))

variable (X : HomotopyCategory.Minus A)

end CategoryTheory.HomotopyCategory.Minus.Ambient
