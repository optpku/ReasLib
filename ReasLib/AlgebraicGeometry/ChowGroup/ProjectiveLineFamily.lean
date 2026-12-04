/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily

/-!
# Projective-line families and Chow groups

This module re-exports the geometry of closed subschemes in the product with
the relative projective line, including their restrictions at zero and
infinity. It also exposes associated cycles, with multiplicities given by
lengths at generic points, and Chow groups modulo rational equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.ProjectiveLineFamily

end AlgebraicGeometry.ProjectiveLineFamily
