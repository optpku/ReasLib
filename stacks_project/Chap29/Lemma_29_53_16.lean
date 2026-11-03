/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata.EmptyFiber

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 29.53.16: let `f : Y ⟶ X` be a finite-type morphism of schemes with `Y` reduced and
`X` Nagata. If `x'` is a one-dimensional point of the normalization of `X` in `Y` and the fiber
of `Y ⟶ f.normalization` over `x'` is empty, then the stalk at `x'` is a discrete valuation
ring. -/

