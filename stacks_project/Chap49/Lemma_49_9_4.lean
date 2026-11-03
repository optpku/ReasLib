/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.BaseChange
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

/- Lemma 49.9.4: in a cartesian square of Noetherian schemes with f flat and
quasi-finite, the different closed subscheme R of f and the different R' of the
base-changed morphism satisfy that Y' → Y induces a bijective closed immersion
R' → R ×_Y Y'; if g is flat or ω_{Y/X} is invertible, then R' equals that
pullback. -/

