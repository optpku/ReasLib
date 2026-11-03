/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Flat.MvPolynomial
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open scoped TensorProduct

namespace MvPolynomial

/- Exercise 111.5.2 (1): find an injection whose tensor is not injective for
the variable ideal in `k[X, Y]`. -/

/- Exercise 111.5.2 (2): find an injection whose tensor is not injective for
the quotient by the variable ideal in `k[X, Y]`. -/

end MvPolynomial
