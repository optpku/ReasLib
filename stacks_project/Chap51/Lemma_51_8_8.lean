/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.LocalCohomology.Finiteness
import StacksCheckRecall

universe u

@[expose] public section

/- Lemma 51.8.8: degree-one local cohomology is finite exactly when, for every
 associated prime outside `V(I)`, every prime containing it and `I` gives a
 completed quotient localization with no associated-prime quotient of Krull
 dimension one. -/

