/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein.Locus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Gorenstein

/-!
# Dualizing complexes and the Gorenstein locus

This module collects the scheme-local dualizing and Gorenstein interfaces together
with derived tensor products, stalkwise Tor dimension, and the structure sheaf as a
complex. These are the ingredients for studying dualizing complexes on the locus
where the local rings are Gorenstein.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived
open RingedSpace.ModuleDerived.KFlat
open DerivedCategory.DerivedTensor.Right.Monoidal

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex

namespace AlgebraicGeometry.Scheme.Gorenstein

end AlgebraicGeometry.Scheme.Gorenstein
