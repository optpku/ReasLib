/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.AtWorstNodalResolution

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 55.14.3: a quasi-compact at-worst-nodal relative-dimension-one scheme over a
discrete valuation ring with smooth generic fibre admits a finite sequence of blowups at
singular closed points, preserving at-worst-nodality at every stage and ending in a regular
scheme. -/

