/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.FinitePresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 32.10.2 (1): finitely presented modules on the limit descend to a stage. -/

/- Lemma 32.10.2 (2): morphisms between pullbacks of finitely presented stage modules descend
after passing to a later stage. -/

/- Lemma 32.10.2 (3): equality of morphisms detected on the limit is detected at a later
stage. -/

