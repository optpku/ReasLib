/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.OpenExtension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 29.42.5: an `S`-morphism from an open subscheme `U` of `X` to a proper
`S`-scheme extends to an open neighbourhood of a closure point `x` when the stalk at `x` is a
valuation ring and `X` is reduced with finitely many irreducible components or Noetherian. -/

