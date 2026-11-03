/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Morita

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/- Theorem 36.18.2: for a quasi-compact quasi-separated scheme `X`, there is an integral
cochain differential graded algebra whose homology is nonzero in only finitely many degrees
and whose derived category is linearly triangulated equivalent to `D_QCoh(𝒪_X)`. -/

