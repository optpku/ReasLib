/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Devissage.CompleteAt.Decomposition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped DirectSum

universe u

/- Remark 38.12.3: the conclusion of Lemma 38.12.2 remains valid when flatness is
assumed only at a chosen prime `q` over `r`, provided a complete dévissage at `q` is given. -/

