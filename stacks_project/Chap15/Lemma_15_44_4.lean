/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Etale.Dedekind

@[expose] public section

/-!
@stack 0AP2

Lemma 15.44.4 is owned by the reusable etale-over-Dedekind API.  The local conclusion is recalled
through the field-or-DVR alternative because Mathlib's `IsDedekindDomain` includes fields whereas
`IsDiscreteValuationRing` does not.
-/

