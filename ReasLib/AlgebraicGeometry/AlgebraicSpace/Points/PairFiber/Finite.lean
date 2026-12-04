/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Finite.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Finiteness of pair fibres of algebraic spaces

This module re-exports finite types and pair fibres, the sets of points of a
common source that map to specified points in two targets. It also re-exports
finite type and étale morphisms, locality criteria for quasi-finiteness, and
decent algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

end AlgebraicGeometry.AlgebraicSpace.Points
