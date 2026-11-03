/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.LocalSurjectivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 39.20.4 (1): two points have the same class in the quotient sheaf exactly when a
covering family makes them the source and target of local arrows in the pre-equivalence
relation. -/

/- Lemma 39.20.4 (2): the represented relation maps locally surjectively onto the kernel pair
of the quotient map. -/

