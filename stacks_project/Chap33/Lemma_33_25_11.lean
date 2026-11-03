/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.Stratification

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.25.11: a finite-type scheme over a field admits, after a finite purely inseparable
extension and reduction, a finite descending filtration by closed subschemes whose successive
locally closed strata are smooth over the extended field. -/

