/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.VectorBundle
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree

/-!
# Vector bundle pullback in bivariant intersection theory

This module re-exports bivariant composition and flat pullback together
with the construction of vector bundles as relative spectra of symmetric
algebras. It also brings in Chow group homotopy invariance, in which flat
pullback along the bundle projection shifts degree by the rank.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
