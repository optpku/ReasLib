/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.RelativeDimension

/-!
# Fitting ideals and syntomic morphisms

This module re-exports the representability framework for Fitting ideal loci,
the theory of relative differentials, and the local criterion for smoothness.
It also gathers local finite presentation for syntomic morphisms and the
fixed-relative-dimension condition that the local fibre dimension be the same
at every source point.
-/

@[expose] public section

open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
