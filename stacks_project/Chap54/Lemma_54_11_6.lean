/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Completion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

universe u

/- Lemma 54.11.6 (1): if the complement of the special fibre in the completion base change
of a locally finite type scheme over a Noetherian local ring is normal, then the normalization
morphism of the original scheme is finite. -/

/- Lemma 54.11.6 (2): under the same normality hypothesis, base change of the normalization
to the maximal-ideal completion is the normalization of the completed base change, compatibly
over that base-changed scheme. -/

