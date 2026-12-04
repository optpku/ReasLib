/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle

/-!
# Intersection cycles

This module re-exports the intersection cycle interface for closed subschemes. It
provides the expected dimension of the intersection of two integral closed subschemes
of a variety and exposes the Serre intersection multiplicity API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData
