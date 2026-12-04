/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.PointBlowupSequence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution.Curve
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian

/-!
# Tools for embedded resolution of curves

This module re-exports strict transforms under blowups, the ingredients for
successive point blowups, and the curve resolution imports. It also supplies
local Noetherianity for closed subschemes cut out by ideal sheaves on locally
Noetherian ambient schemes.
-/

@[expose] public section

open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
