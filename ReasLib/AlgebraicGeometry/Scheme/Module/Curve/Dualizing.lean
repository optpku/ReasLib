/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.CohenMacaulay

/-!
# Dualizing complexes and Riemann–Roch on curves

This module re-exports the Riemann–Roch and Cohen–Macaulay dualizing-complex
modules. Their imports bring together duality for proper morphisms, dualizing
modules, and the degree and arithmetic genus of curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme Scheme.DerivedQCoh
open ProperDualizingComplex
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
