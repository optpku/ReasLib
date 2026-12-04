/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Locus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.LocalConcentration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.CohenMacaulay

/-!
# Dualizing complexes and Cohen–Macaulay loci

This module re-exports duality for dualizing complexes, local concentration
of cohomology, and the theory of Cohen–Macaulay modules. It also re-exports
the Cohen–Macaulay locus of a locally Noetherian scheme, defined by the
Cohen–Macaulay condition on its local rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
