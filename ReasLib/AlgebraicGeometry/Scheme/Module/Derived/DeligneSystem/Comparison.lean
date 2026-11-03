/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem
public import ReasLib.CategoryTheory.Pro.HomColimit

/-!
# The Hom-colimit comparison for a Deligne system

This module constructs the canonical map from the colimit of morphisms out of the stages of a
Deligne system to morphisms out of its constant restricted value.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X U : Scheme.{v}} {j : U ⟶ X}
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
