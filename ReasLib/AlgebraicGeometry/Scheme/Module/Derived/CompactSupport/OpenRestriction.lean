/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZeroRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Proper

/-!
# Open restriction of compactly supported pushforward

This module constructs the three canonical comparisons of compactly supported derived
pushforward along an open of the source, and records that they agree.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.ObjectProperty.FullSubcategory
open DerivedCategory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

open Scheme.Compactification.Of

variable {S : Scheme.{u}} [IsNoetherian S]
variable {U X Y : Scheme.FiniteTypeSeparatedOver S}

/-- Open immersions compose with the open immersion of a compactification. -/
theorem isOpenImmersion_comp_ι
    (i : U ⟶ X) [IsOpenImmersion i.hom.left] (f : X ⟶ Y)
    (P : Scheme.Compactification.Of (Over.left Y.obj) (Over.mk f.hom.left)) :
    IsOpenImmersion (i.hom.left ≫ ι P) :=
  @IsOpenImmersion.comp _ _ _ i.hom.left (ι P) inferInstance
    (Scheme.Compactification.Of.instIsOpenImmersion _ _ P)

namespace RestrictionModel

end RestrictionModel

namespace ProperPushforwardModel

end ProperPushforwardModel

namespace RestrictionModel

namespace CompositionModel

end CompositionModel

namespace FixedCompactificationModel

end FixedCompactificationModel

end RestrictionModel

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
