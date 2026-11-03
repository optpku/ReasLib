/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OrdinaryColimit

/-! A bounded coherent extension of the actual source input is selected from
the existing normalized Deligne owner. Its restriction comparison is constructed
from that owner's specified constant restriction; no extension iso is an input. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

open DeligneSystem

variable {X U : Scheme.{u}} [IsNoetherian X] [IsNoetherian U]
variable (j : U ⟶ X) [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
