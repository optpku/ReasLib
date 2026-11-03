/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.CharacteristicZero
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Lifting

/-!
# Degree via characteristic-zero coefficient change

The function-field degree of a projective-line endomorphism can be read after
lifting to a characteristic-zero domain and changing coefficients, including
to `ULift ℂ`. A general finite-type scheme over a finite field need not admit
such a lift.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Remark 64.3.11 (1) -/

/- Remark 64.3.11 (2) -/

#check AlgebraicGeometry.SchemeOverField.liftsToCharZero

