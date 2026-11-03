/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple standard modules over full matrix rings

This leaf owns the elementary matrix-module fact independently of central simple algebra theory.
-/

@[expose] public section

open scoped Matrix.Module

universe u v

namespace IsSimpleModule

variable {K : Type u} [DivisionRing K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

end IsSimpleModule
