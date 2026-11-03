/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup.Approximation
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 38.37.3: for an almost blowup square over a quasi-compact and
quasi-separated scheme `X`, the canonical strict transform is the limit in `Over X'`
of a directed inverse system of finite-presentation closed subschemes whose composites
to `X` are again almost blowup squares. -/

