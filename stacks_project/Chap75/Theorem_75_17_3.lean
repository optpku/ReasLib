/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Morita
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Theorem 75.17.3: for a scheme `S` and a quasi-compact quasi-separated algebraic
space `X` over `S`, there is an integral cochain differential graded algebra whose
homology is nonzero in only finitely many degrees and whose derived category is
linearly triangulated equivalent to `D_QCoh(𝒪_X)`. -/

