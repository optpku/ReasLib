/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Bertini
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

noncomputable section

universe u

/- Remark 37.32.4: over an algebraically closed field, a smooth irreducible scheme of
dimension at least two with a closed immersion into projective space has a hyperplane whose
scheme-theoretic intersection with it is smooth and irreducible. -/

