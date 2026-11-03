/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.SheafDerivation
import StacksCheckRecall

open AlgebraicGeometry.Scheme.Crystalline

universe u

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

/- Definition 60.12.1: in Situation 60.7.5, an `S`-derivation of the crystalline
structure sheaf into a sheaf of modules on the small crystalline site is a natural
additive Leibniz map, vanishing on factoring base opens and respecting divided powers. -/

