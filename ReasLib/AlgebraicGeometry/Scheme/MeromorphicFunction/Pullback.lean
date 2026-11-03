/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.FiniteGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
public import ReasLib.AlgebraicGeometry.Scheme.WeaklyAssociatedPoints.GenericPoints
import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints.GenericPoints
import ReasLib.AlgebraicGeometry.Scheme.Module.RegularSection
import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ZeroDivisor
import ReasLib.RingTheory.Localization.TotalQuotient

/-!
# Pullbacks of meromorphic functions on schemes

This file gives geometric conditions ensuring that a scheme morphism preserves regular
meromorphic denominators under pullback.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom.MeromorphicFunction

end AlgebraicGeometry.Scheme.Hom.MeromorphicFunction
