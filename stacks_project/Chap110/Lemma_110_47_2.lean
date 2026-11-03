/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Injective
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 110.47.2: there exists an affine scheme `X = Spec A` whose underlying
topological space is Noetherian and an injective `A`-module `I` such that
`tilde I` has nonvanishing `H^1` on some quasi-compact open `U` of `X`. -/

