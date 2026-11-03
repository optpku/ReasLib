/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Multiplicity-one components of scheme-theoretic intersections

This module records the associated-cycle consequences of a multiplicity-one
component in a proper intersection of closed subschemes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : SchemeOverField k) [Variety X] [Scheme.Regular X.left]
  (r s : ℕ) (Y Z : X.left.IdealSheafData)

end AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
