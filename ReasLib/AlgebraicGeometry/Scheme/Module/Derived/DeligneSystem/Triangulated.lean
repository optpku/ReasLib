/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem
public import ReasLib.CategoryTheory.Pro.HomColimit

/-!
# Distinguished triangles of Deligne systems

This module relates positive inverse systems of distinguished triangles to the pro-objects
presented by Deligne systems.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X U : Scheme.{v}} {j : U ⟶ X}
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

/-- The pro-object in the ambient derived category presented by a positive inverse system of
bounded complexes with coherent cohomology. -/
noncomputable abbrev boundedProObject
    (K : PNatInverseSystem Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]) :
    Pro (DerivedCategory X.Modules) :=
  (@Pro.lim (DerivedCategory X.Modules) _ (OrderDual ℕ+) _ _ _ _).obj
    (K ⋙ ambient (SheafOfModules.isCoherent X.ringCatSheaf))

end AlgebraicGeometry.Scheme.ModuleDerived
