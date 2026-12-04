/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocallyShiftedSingle
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.LocalConcentrationAt
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FlatQuasiFinite

/-!
# Upper shriek and Cohen–Macaulay morphisms

This module re-exports Cohen–Macaulay morphisms and the upper shriek
theory for flat quasi-finite morphisms. It also exposes local concentration
of cohomology and complexes that are locally shifts of sheaves placed in a
single degree.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
