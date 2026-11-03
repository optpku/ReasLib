/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Trivial.Small

import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Crystalline

/- 60.9.1.2: in Situation 60.7.5, the trivial crystalline functor
from `X.smallZariskiSite` to `smallCrystallineSite S I γ h_compatible X x₀`
sends an open object `U` to the identity thickening `(U, U, ∅)`. -/

/- The object of the small crystalline site assigned to `U` has the explicit
identity-thickening crystalline object as its underlying object. -/

end Crystalline
end Scheme
end AlgebraicGeometry
