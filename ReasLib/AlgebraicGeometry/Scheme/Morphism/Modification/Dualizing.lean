/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualizingModule
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative

/-!
# Dualizing complexes and modifications

This module re-exports material on dualizing modules, higher direct images,
and cohomology for modifications. Its imports also cover affine comparison
for derived internal Hom and relative normalization of dualizing complexes
along finite type morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex

universe u

namespace AlgebraicGeometry.IsModification

end AlgebraicGeometry.IsModification
