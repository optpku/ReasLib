/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.FractionRing
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.SingularPointSequence

/-!
# Singular-point blowups and nodal morphisms

This module re-exports singular-point blowup sequences, regularity, and smoothness
alongside the theory of at-worst-nodal morphisms. In the latter theory, the singular
subscheme of a syntomic morphism of relative dimension one is cut out by the first
Fitting ideal of the relative differentials and is required to be unramified over
the base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.SingularPointBlowupSequence

end AlgebraicGeometry.Scheme.SingularPointBlowupSequence

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
