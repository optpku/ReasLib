/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.SingularPointSequence
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.RingTheory.Gorenstein.Local
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Blowups and rational double points

This module gathers the ingredients for studying rational double points by
blowing up singular points. It re-exports singular-point blowup sequences,
normality and regularity of schemes, and the local-ring modules on rational
singularities, the Gorenstein condition, and adic completion.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
