/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Restriction of algebraic cycles to open subschemes

This file defines coefficientwise restriction of integer algebraic cycles to open subschemes and
records its local-finiteness and coefficient formulas.
-/

@[expose] public section

open Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Scheme.{u}}

end AlgebraicGeometry.AlgebraicCycle
