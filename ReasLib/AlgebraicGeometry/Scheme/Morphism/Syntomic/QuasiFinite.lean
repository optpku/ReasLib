/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberEulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.TorAmplitude
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.LocalCompleteIntersection
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic

/-!
# Quasi-finite syntomic morphisms

This module characterizes quasi-finite syntomic morphisms using local complete
intersections, affine presentations, and the derived naive cotangent complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

