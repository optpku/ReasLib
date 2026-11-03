/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.Topology.ClosedPoints
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed Points of Locally Noetherian Schemes

Existence and specialization of closed points for locally Noetherian schemes,
with the corresponding obstruction to a homeomorphism from a space without
closed points.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u v

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
