/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.ToExterior
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.SecondOrder
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.CohomologyProduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity

/-!
# Derived internal Hom and ideal quotients on ringed spaces

This module re-exports functoriality of derived internal Hom and products on derived cohomology.
It also brings together second-order ideal quotients, regularity of modules on ringed spaces,
and the passage from tensor powers to exterior powers for module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpace
open SheafOfModules.RingedSite
open DerivedCategory MonoidalClosed ModuleDerived ExteriorPower
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSubobject

end AlgebraicGeometry.RingedSpace.IdealSubobject
