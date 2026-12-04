/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement

/-!
# Proper morphisms and divisor chart modifications

This module re-exports proper morphisms of schemes, the blowup and pullback interface
for divisor complex chart modifications, and open complements of ideal-sheaf supports.
These imports provide the setting for studying a modification over the open complement
of its center.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace IsGoodTripleModification

end IsGoodTripleModification

end AlgebraicGeometry.Scheme
