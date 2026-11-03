/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Module.FiniteLength.Determinant.CoefficientField

open CategoryTheory
open scoped TensorProduct

universe u v w

/- Remark 42.68.9 (1): a finite family of finite-length modules over an equal-characteristic
local ring has a common annihilating ideal whose quotient admits a residue-field section. -/

/- Remark 42.68.9 (2): restriction along the coefficient-field section makes the dimension
of each module equal to its length over the original local ring. -/

/- Remark 42.68.9 (3): the determinant line is identified with the top exterior power by
the explicit coefficient-field comparison. -/

/- Remark 42.68.9 (4): these comparisons are compatible with the determinant isomorphisms
attached to short exact sequences annihilated by the common ideal. -/

