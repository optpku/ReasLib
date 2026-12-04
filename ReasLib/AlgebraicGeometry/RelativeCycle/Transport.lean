/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.BaseChange
public import ReasLib.AlgebraicGeometry.RelativeCycle.Functoriality
public import ReasLib.AlgebraicGeometry.RelativeCycle.ClosedImmersion

/-!
# Transport of relative cycles

This module re-exports base change for relative cycles and the functoriality
of restriction, flat pullback, and proper pushforward on fibre cycle families.
It also re-exports the theory of closed immersions alongside those operations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
