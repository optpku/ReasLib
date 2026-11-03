/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
import StacksCheckRecall

/-!
# Chap10 10.70.3 target-surjectivity recall

Surjectivity and kernel membership are properties of the canonical tensor
comparison, not separate chart-specific constructions.  The reusable forms
are exported by `AffineBlowupChart.BaseChange.tensorMap` and its quotient
comparison; this compatibility leaf deliberately has no duplicate proof
chain.
-/

@[expose] public section

open scoped AffineBlowupChart TensorProduct

end
