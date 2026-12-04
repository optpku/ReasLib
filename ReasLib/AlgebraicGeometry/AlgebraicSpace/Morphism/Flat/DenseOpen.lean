/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.SchemeTheoreticDensity

/-!
# Flat morphisms and scheme-theoretically dense opens of algebraic spaces

This module re-exports immersions, including open immersions, and the
finite-type and flatness predicates for morphisms of algebraic spaces.
It also re-exports scheme-theoretic density of open subspaces, tested by
scheme-theoretic dominance after pullback to étale scheme charts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion

end AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion
