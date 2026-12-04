/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Imports for the relative de Rham spectral sequence

This module reexports maps of de Rham complexes and their derived direct
images, along with relative cup products and derived coefficient modules for
differential operators. It also includes convergence for spectral sequences
of filtered complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open DerivedCategory.DerivedTensor
open DerivedCategory.DerivedTensor.Bifunctor
open FilteredComplex.Cohomology.Convergence
open SheafOfModules.RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Modules.Kunneth
open AlgebraicGeometry.Scheme.RelativeCupProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham
