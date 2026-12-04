/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction

/-!
# Open immersions and Deligne systems on compactifications

If a structure morphism is an open immersion, the composite of the interior
immersion of its compactification with the proper structure morphism is
again an open immersion. The compactification triangle identifies that
composite with the original morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

section ProperPushforwardAlong

variable {X Y U : Scheme.{v}} (f : X ⟶ Y) (j' : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian Y] [IsNoetherian U]
variable [IsProper f] [IsOpenImmersion j']

end ProperPushforwardAlong

variable {X U : Scheme.{v}}

/-- The compactification triangle identifies the original open immersion with the composite of
the interior immersion and the proper structure morphism. -/
theorem isOpenImmersion_compactification_comp
    {S : Scheme.{v}} {X : Over S} (hX : IsOpenImmersion X.hom) (P : Compactification.Of S X) :
    IsOpenImmersion (Compactification.Of.ι P ≫ P.obj.right.hom) :=
  (Over.w P.obj.hom).symm ▸ hX

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
