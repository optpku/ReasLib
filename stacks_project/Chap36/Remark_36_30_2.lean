/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.ProperSupportFlatBaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Remark 36.30.2 (1): derived global sections of a finitely presented module that is flat
over an affine base and has proper support form a perfect derived module, hence admit a bounded
finite-projective complex model. -/

/- Remark 36.30.2 (2): for every affine base change `A → A'`, the canonical comparison
from scalar extension of derived global sections to the derived global sections of the
base-changed module is an isomorphism. -/

