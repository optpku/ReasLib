/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion.FlatFinitePresentation

/-!
# Fiber dimensions and relative quasi-regular immersions

This module re-exports local fiber dimension, defined by the local topological
Krull dimension of the scheme-theoretic fiber. It also brings together the APIs
for flatness, finite presentation, and relative quasi-regular immersions over
flat, locally finitely presented morphisms.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.RelativeQuasiRegularImmersion

end AlgebraicGeometry.RelativeQuasiRegularImmersion
