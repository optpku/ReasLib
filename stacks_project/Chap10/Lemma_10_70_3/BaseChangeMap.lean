/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
import StacksCheckRecall

/-!
# Chap10 10.70.3 base-change recall

The tensor comparison, its chart map, and the fraction evaluation formulas
are shared ReasLib infrastructure.  This leaf intentionally contains no
second compatibility owner; it remains only as a stable module-level recall
for older import graphs.
-/

@[expose] public section

open scoped AffineBlowupChart TensorProduct

@[stacks 0BIP] #check @AffineBlowupChart.BaseChange.element
#check @AffineBlowupChart.BaseChange.Target

end
