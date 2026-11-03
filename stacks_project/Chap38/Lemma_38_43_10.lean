/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.EtaFlattening

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 38.43.10: a good effective-Cartier-divisor and perfect-derived-module triple admits a
finitely presented closed subscheme of the divisor containing its maximal finite-free locus. On
this subscheme, the pulled-back derived η-complex has finite locally free cohomology, with stalk
ranks agreeing with those of the original complex over that locus. -/

