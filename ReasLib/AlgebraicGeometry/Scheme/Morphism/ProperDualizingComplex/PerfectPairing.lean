/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Pairing
public import ReasLib.AlgebraicGeometry.Scheme.K0.PerfectComparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality

/-!
# Duality pairings and perfect complexes

This module combines the imports for duality pairings with closed monoidal
duality for perfect complexes. It also brings in the comparison between
the Grothendieck group of perfect complexes and the Grothendieck group of
coherent sheaves on a Noetherian scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open MonoidalClosed.Dual.Pairing
open Scheme.Hom
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
