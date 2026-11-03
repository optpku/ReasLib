/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Total
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Regular
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.Regularity

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

end AlgebraicGeometry.ChowGroup
