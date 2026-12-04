/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Uniqueness of dualizing complexes

This module collects the local theory of dualizing complexes, derived tensor
products, and tensor-invertible objects. This is the setting for comparing
choices of dualizing complex by tensoring with an invertible complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace RingedSpace.ModuleDerived
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
