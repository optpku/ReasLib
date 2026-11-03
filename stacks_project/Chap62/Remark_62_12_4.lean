/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.Action

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RelativeCycle

noncomputable section

universe u

/- Remark 62.12.4: Every nonnegative-degree cycle-level action compatible with proper
pushforward, flat pullback, and trivial-restriction Gysin maps is induced by a relative
cycle on every locally finite type base change. -/

