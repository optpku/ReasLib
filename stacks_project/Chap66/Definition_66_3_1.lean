/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
import StacksCheckRecall

@[expose] public section

universe u

/- Definition 66.3.1 (1): an algebraic space `X` over a scheme `S` is separated if
`extendBaseTerminal X` is separated, equivalently if `diag (extendBaseTerminal X)` is a
closed immersion. -/

/- Definition 66.3.1 (2): an algebraic space `X` over a scheme `S` is locally separated if
`extendBaseTerminal X` is locally separated, equivalently if `diag (extendBaseTerminal X)` is
an immersion. -/

/- Definition 66.3.1 (3): an algebraic space `X` over a scheme `S` is quasi-separated if
`extendBaseTerminal X` is quasi-separated, equivalently if `diag (extendBaseTerminal X)` is
quasi-compact. -/

/- Definition 66.3.1 (4): an algebraic space `X` over a scheme `S` is Zariski locally
quasi-separated if `extendBaseTerminal X` admits a Zariski covering by quasi-separated open
subspaces. -/

