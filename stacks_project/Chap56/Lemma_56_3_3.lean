/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Linear
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra TensorProduct

universe u

namespace ModuleCat
namespace EilenbergWatts

/- Lemma 56.3.3

The Stacks Project uses commutative rings and writes modules on the right.  In the
library this convention is represented by `ModuleCat Aᵐᵒᵖ` and `ModuleCat Bᵐᵒᵖ`,
while the coefficient module is viewed through the canonical restriction from
`A ⊗[R] B` to `A ⊗[R] Bᵐᵒᵖ`.
-/

end EilenbergWatts
end ModuleCat
