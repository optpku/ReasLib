/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope

/-!
# Relative divided-power envelope diagrams

This module re-exports relative envelope diagrams `B ⟶ D ⟶ B ⧸ J`, in which the first
map sends `J` into the distinguished divided-power ideal of `D` and the composite is
the quotient map. The imported API includes construction from compatible maps and a
view of the diagram as composable arrows.
-/

@[expose] public section

universe u

