/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.ChernClass

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 42.41.3: The curve degree of a constant-rank finite locally free module on a
proper scheme over a field of dimension at most one is the degree of its first Chern class
capped with the degree-one fundamental class. -/

