/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Finite

/-!
# Cycles of structure sheaves of closed subschemes

This file identifies the support of the pushed-forward structure sheaf of a closed subscheme
and compares its associated cycle with the cycle of the closed subscheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

end AlgebraicGeometry.Scheme.IdealSheafData
