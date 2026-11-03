/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealQuotient.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Example 26.4.3: a locally surjective quotient of `𝒪_X` is carried by its closed support;
its canonical inclusion is a closed immersion when the kernel is locally generated. -/

#check LocallyRingedSpace.SupportedQuotient.pushforwardComparison

/- An ideal quotient is the canonical specialization obtained from a locally generated ideal
subobject. -/

