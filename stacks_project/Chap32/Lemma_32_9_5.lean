/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.9.5: a locally finite type morphism `f : X ⟶ S`, with `X` quasi-compact and
quasi-separated and `S` quasi-separated, presents `X` as a directed limit of quasi-compact,
quasi-separated schemes of finite presentation over `S`; all transition morphisms and all
projections from `X` are closed immersions. -/

