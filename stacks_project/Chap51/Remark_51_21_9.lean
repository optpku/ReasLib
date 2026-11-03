/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.QuotientComplex

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory
namespace DerivedCategory
namespace IdealPower
namespace QuotientComplex

/- Remark 51.21.9
   For a bounded complex `M` of finite modules over a Noetherian ring, the canonical map from
   the system `M ⊗ᴸ[A] (A ⧸ I ^ (n + 1))` to the system of termwise quotients
   `M / I ^ (n + 1) M` has an inverse after a single uniform shift. -/

end QuotientComplex
end IdealPower
end DerivedCategory
end CategoryTheory
