/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IntegerDegree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme Scheme.Hom Scheme.Modules
open Scheme.DerivedQCoh
open ProperDualizingComplex
open scoped MonoidalCategory

universe u

/- Lemma 53.5.2 (Riemann-Roch) (1): the curve dualizing module is invertible. -/

/- Lemma 53.5.2 (Riemann-Roch) (2): the degree of the curve dualizing module is `-2` times the
Euler characteristic of the structure sheaf. -/

/- Lemma 53.5.2 (Riemann-Roch) (3): the Riemann–Roch formula for a finite locally free module
of constant rank. -/

/- Lemma 53.5.2 (Riemann-Roch) (4): cohomology finranks agree in complementary integer degrees. -/

