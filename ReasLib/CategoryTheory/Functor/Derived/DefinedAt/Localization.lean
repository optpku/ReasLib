/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Left
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizing the Essential-Constancy Domain of a Derived Functor

Stacks 05SE concerns the full subcategory `E` of objects at which `RF` (resp. `LF`) is defined in
the sense of 05S9, i.e. where the localization-indexed diagram is essentially constant.  This leaf
restricts the denominators to `E`, records that they are morphisms of `E` (part (3)) and are
inverted by the derived functor (part (4)), and provides the induced factorization of the derived
functor through the localization of `E` (part (7)), together with the canonical shift
comparisons.  The triangulated parts live in `DefinedAt.Triangulated`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.RightDerived.DefinedAt

/-- The localization class obtained by restricting `S` to the essential-constancy domain
`E` of the right-derived functor: `S_E = Arrows(E) ∩ S`. -/
@[stacks 05SE "restricted denominators on the right essential-constancy domain"]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (objects F S) S

namespace objects

end objects

namespace localizationFactorization

end localizationFactorization

section Shift

variable [HasShift D ℤ] [HasShift D' ℤ] [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

end Shift

end Functor.RightDerived.DefinedAt

namespace Functor.LeftDerived.DefinedAt

/-- The localization class obtained by restricting `S` to the essential-constancy domain
`E` of the left-derived functor: `S_E = Arrows(E) ∩ S`. -/
@[stacks 05SE "restricted denominators on the left essential-constancy domain"]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (objects F S) S

namespace objects

end objects

namespace localizationFactorization

end localizationFactorization

section Shift

variable [HasShift D ℤ] [HasShift D' ℤ] [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

end Shift

end Functor.LeftDerived.DefinedAt

end CategoryTheory
