/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.EtaFlattening.RankProfile

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 38.43.12: for a chosen η-flattening subscheme and an integer cohomological rank
profile, there is a clopen open containing the inverse image of the maximal rank-profile open
scheme-theoretically, on which the restricted η-pullback has that rank profile. -/

