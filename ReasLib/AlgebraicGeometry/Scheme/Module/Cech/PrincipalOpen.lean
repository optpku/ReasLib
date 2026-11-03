/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Ordered

/-!
# Principal-open module-valued Čech complexes

This module specializes the ordered module-valued Čech complex to a finite family of principal
opens of a scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.ModuleCech.Ordered

noncomputable section

universe u

namespace ModuleCech

variable {X : Scheme.{u}}

end ModuleCech

end
