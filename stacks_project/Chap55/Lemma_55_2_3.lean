/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap55.Lemma_55_2_2
public import ReasLib.LinearAlgebra.Matrix.NegativeSemidefinite
import StacksCheckRecall

@[expose] public section

open scoped BigOperators
open Matrix

/- Lemma 55.2.3 (1): a symmetric real matrix with nonnegative off-diagonal
entries, a positive kernel vector, and no proper nonempty subset disconnected
from its complement has nonpositive quadratic form. -/

/- Lemma 55.2.3 (2): under the same hypotheses, the quadratic form vanishes
exactly on the real multiples of the positive kernel vector. -/

