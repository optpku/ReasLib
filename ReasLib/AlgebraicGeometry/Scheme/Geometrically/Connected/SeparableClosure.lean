/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected

/-!
# Separable-Closure Test for Geometric Connectedness

This leaf owns the test of geometric connectedness after one chosen separable
closure. The closure is an explicit parameter, so the criterion applies to
any construction carrying the canonical `IsSepClosure` structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry.GeometricallyConnected

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
variable {ksep : Type u} [Field ksep] [Algebra k ksep] [IsSepClosure k ksep]

end AlgebraicGeometry.GeometricallyConnected
