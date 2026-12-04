/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.IdealQuotient
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity.Conormal

/-!
# Derived duality for ideal quotients

This module re-exports internal Hom, derived internal Hom, and derived tensor products for
the study of duality for quotients by ideal sheaves. It also gathers the constructions used
to study the conormal module locally, including finite local freeness criteria, stalk ranks,
exterior powers of module sheaves, and derived restriction to open subspaces.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpace
open SheafOfModules.RingedSite.InternalHom
open DerivedCategory MonoidalClosed ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSubobject

end AlgebraicGeometry.RingedSpace.IdealSubobject
