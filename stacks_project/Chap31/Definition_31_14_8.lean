/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
import StacksCheckRecall

@[expose] public section

/-!
# Definition 31.14.8

@stack 02OQ

The canonical owner is `AlgebraicGeometry.Scheme.zeroScheme`.
-/

universe u

variable {X : AlgebraicGeometry.Scheme.{u}}

/- Definition 31.14.8: For a scheme `X`, an invertible module sheaf `ℒ`, and a global
section `s`, the zero scheme `Z(s)` is the closed subscheme cut out by the ideal sheaf
defined by the image of the dual section. -/

