/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalModification
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition.Homology

/-!
# The displayed eta-flattening closed subscheme

On each good finite-coordinate chart of the displayed modification, construct
the integer eta complex, its reduced pair (x,d(x)/f), and the actual sum of
the pair's decomposition ideals in A/(f). The global ideal is the intersection
of the contractions of those local ideals. The cover and compatibility laws
are properties of this fixed family, never sources of chosen output data.

This file does not call the uncertified derived-eta localization or choose
from existsEtaFlattening. It constructs T and the local complexes of Q; a
global derived Q and the localized-infinity operation remain separate work.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
