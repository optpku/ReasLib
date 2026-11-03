/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Transport
import StacksCheckRecall

/-!
# Chap10 10.70.3 localization recall

The former version of this support leaf rebuilt the Rees grading, degree-zero
coefficients, and the chart-to-localization comparison locally.  Those are
library constructions now.  This module is kept as a stable import path while
downstream code moves to the canonical ReasLib owners below.
-/

@[expose] public section

open scoped AffineBlowupChart TensorProduct

#check @ReesAlgebra.Grading.zeroAlgebraMap

end
