/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.LocalRing
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.PointIntersection
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Ideal

/-!
# Imports for strict transforms of regular curves

This module gathers the imports for strict transforms under blowups, reduced
point closures, and intersections at a point. It also re-exports Noetherian
schemes, regular local rings, and the local ring of a closed subscheme at a
point of its support.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
