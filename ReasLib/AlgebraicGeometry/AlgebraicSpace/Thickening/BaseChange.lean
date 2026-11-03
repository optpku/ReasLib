/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Arrow
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FiniteOrder

/-!
# Base change of thickenings of algebraic spaces

The fibre product of a thickening of algebraic spaces along an arbitrary
morphism is again a thickening, and the resulting square is a morphism of
thickenings. First-order and finite-order thickenings are likewise stable
under this base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsThickening

end IsThickening

namespace Thickening

end Thickening

namespace IsFirstOrderThickening

end IsFirstOrderThickening

namespace IsFiniteOrderThickening

end IsFiniteOrderThickening

end AlgebraicGeometry.AlgebraicSpace
