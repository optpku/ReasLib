/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor

/-!
# Coherence and boundedness for perfect complexes

This module gathers the sheaf-theoretic and derived-category background for
perfect complexes on Noetherian schemes. It re-exports coherence of sheaves on
ringed sites, boundedness interfaces for perfect complexes and their cohomology,
and tensor constructions for complexes and derived objects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open scoped CartesianClosed CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry
namespace RingedSpace
namespace ModuleDerived
namespace IsPerfect

variable {X : Scheme.{u}} [hX : IsNoetherian X]
variable {E L : ModuleDerived X.toRingedSpace}

include hX

end IsPerfect
end ModuleDerived
end RingedSpace
end AlgebraicGeometry
