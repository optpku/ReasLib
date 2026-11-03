/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.CotangentComplex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Transitivity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.InverseImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Transitivity
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain

/-!
# Transitivity for cotangent complexes of ringed spaces

The coefficient-tower triangle is transported to actual derived inverse image
using canonical comparisons of inverse-image presentations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex ComplexShape Opposite AlgebraicTopology TopologicalSpace
open CochainComplex HomotopyCategory SheafOfModules.RingedSite
open scoped Simplicial SheafOfModules.RingedSite.CotangentComplex AlgebraicGeometry

set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open RingedSpace.Hom

variable {X Y Z : RingedSpace.{u}}

namespace CotangentTransitivity

end CotangentTransitivity

end AlgebraicGeometry.RingedSpace
