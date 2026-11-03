/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UnramifiedQuotient
public import stacks_project.Chap58.Proposition_58_11_3_UnramifiedExtension
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.FunctionFieldExtension
universe u

/- Proposition 58.11.3: the quotient uses the actual function-field geometric point and Galois action.
The generic stalk is canonically identified with its residue field by
functionFieldResidueEquiv and functionFieldResidue_triangle. -/

