/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Construction
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace ActualTate

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Syntomic f]

end ActualTate
