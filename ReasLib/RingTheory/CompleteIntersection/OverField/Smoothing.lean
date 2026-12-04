/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.ToNat
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.FittingIdeal.Basic

/-!
# Complete intersections over a field and smoothing

This module re-exports global and local complete intersections, complete intersections over a
field, and the intrinsic Fitting ideals of finite modules. It also makes available the algebra
used to study smoothing over a field, including flat, smooth, and étale algebras, Kähler
differentials, and power series and Laurent series.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace IsGlobalCompleteIntersection

end IsGlobalCompleteIntersection

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

namespace Algebra.IsCompleteIntersectionOver

end Algebra.IsCompleteIntersectionOver
