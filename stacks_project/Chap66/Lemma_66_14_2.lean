/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuotientSheaf.ActionFiniteLocallyFree

/-!
# Free finite locally free quotients

A free action of a finite locally free group scheme has representable fppf quotient,
which is an fppf torsor, under the listed alternatives on `X → S` or `G → S`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

open AlgebraicGeometry.GroupoidScheme

/- Lemma 66.14.2 (1): the fppf quotient sheaf is a scheme. -/

/- Lemma 66.14.2 (2): the quotient morphism is an fppf G-torsor. -/

