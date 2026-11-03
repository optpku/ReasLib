/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Scheme
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.11: in Situation `70.5.5`, if the limit algebraic space `X` is
a scheme, then some stage `X_i` is a scheme; in fact, after passing to a
sufficiently late stage `i₀`, every later stage is a scheme. -/

