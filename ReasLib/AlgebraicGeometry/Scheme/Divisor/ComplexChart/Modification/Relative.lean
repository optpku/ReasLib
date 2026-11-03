/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.EtaFlattening
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.FiniteFreeLocus
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Proper

/-!
# Good-triple modifications of pulled-back complexes

This file records relative consequences of applying a good-triple modification to the derived
pullback of a complex along a morphism of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
