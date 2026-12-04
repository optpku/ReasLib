/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualExt
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NormalizationDegree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Ext

/-!
# Dual Ext sheaves and dualizing complexes

This module re-exports dual Ext sheaves, formed by taking degree `-i` cohomology of
the derived internal Hom out of a module in degree zero, and the cumulative supports
of these sheaves. It also brings together coherent modules on schemes, locality and
normalization degrees for dualizing complexes, and Ext for normalized dualizing
complexes over rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable {ω : RingedSpace.ModuleDerived X.toRingedSpace}

variable (F : X.Modules) [hF : F.IsCoherent]

end AlgebraicGeometry.Scheme.IsDualizingComplex
