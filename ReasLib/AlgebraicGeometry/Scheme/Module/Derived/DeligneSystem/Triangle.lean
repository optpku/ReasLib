/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ProExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure

/-!
# Distinguished triangles of Deligne systems

This module constructs inverse systems of bounded coherent distinguished triangles whose
vertices are Deligne systems.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X U : Scheme.{v}} (j : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

namespace DeligneSystem

end DeligneSystem

end AlgebraicGeometry.Scheme.ModuleDerived
