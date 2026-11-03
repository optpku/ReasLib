/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedPoints.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedPoints.Complement

/-! # Morphisms that are isomorphisms away from a finite family of closed points -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {ι : Type v} [Finite ι] {S : Scheme.{u}}

namespace IsoOverClosedPoints

end IsoOverClosedPoints

end AlgebraicGeometry.AlgebraicSpace
