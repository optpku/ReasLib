/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Morita

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/- Remark 36.18.3 (Variant with support): for a quasi-compact quasi-separated scheme `X`
and a closed subset `T` with quasi-compact complement, there is an integral cochain
differential graded algebra whose cohomology is nonzero in only finitely many degrees and
whose derived category is linearly triangulated equivalent to `D_QCoh,T(𝒪_X)`. -/

