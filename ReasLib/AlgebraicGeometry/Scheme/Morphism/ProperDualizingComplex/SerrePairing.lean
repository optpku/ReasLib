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
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle

/-!
# Serre pairing tools for proper schemes

This module collects the perfect pairing and Cohen–Macaulay duality imports used
to study Serre pairings. It also reexports the Grothendieck group of vector bundles,
with the relations induced by short exact sequences of finite locally free modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.Hom
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace ProperDualizingComplex

end ProperDualizingComplex

end AlgebraicGeometry.Scheme.DerivedQCoh
