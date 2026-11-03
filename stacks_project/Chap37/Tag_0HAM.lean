/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormalLocality
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/- Lemma (0HAM). Formal étaleness is equivalent to point-local formal étaleness,
formal étaleness of the section-ring maps for every compatible affine pair,
and formal étaleness on some compatible affine coverings. -/

