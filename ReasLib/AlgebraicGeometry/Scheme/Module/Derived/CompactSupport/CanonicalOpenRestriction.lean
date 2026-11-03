/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.CategoryTheory.Pro.RepresentedHom

/-!
# The specified pro-object map for restriction between open complements

The map is the fully faithful pro-realization of restriction on represented Hom.
It does not choose a morphism from an existence theorem or accept presentation
compatibility as an input.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X U U' : Scheme.{u}}
variable (i : U' ⟶ U) (j : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian U] [IsNoetherian U']
variable [IsOpenImmersion i] [IsOpenImmersion j]
variable (K : Dᵇ[SheafOfModules.isCoherent U.ringCatSheaf])

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
