/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import stacks_project.Chap37.Lemma_37_9_2

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

universe u

variable {X X' Y Y' : Scheme.{u}}

/- Remark 37.9.3: `IsPerturbation S i j a a' sqA θ b'` is the Lean rendering of
`b' = θ · a'`; its characterization states that the structure-sheaf maps differ by the
derivation associated to `θ` in Equation 37.9.1.1. -/

