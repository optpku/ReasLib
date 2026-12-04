/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.CompleteIntersection.Fiber

/-!
# Geometric fiber properties and finiteness of ring maps

This module re-exports results on geometric connectedness, irreducibility, and
reducedness for scheme morphisms. These properties describe the behavior of
fibers under field extension. It also re-exports the ring-theoretic theory of
flatness, finite type, and finite presentation, together with material on
complete intersections and fibers.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace RingHom

namespace FiniteTypeCounterexample

end FiniteTypeCounterexample

end RingHom
