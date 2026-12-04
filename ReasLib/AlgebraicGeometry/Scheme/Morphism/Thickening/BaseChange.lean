/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening


/-!
# Imports for base change of thickenings

This module brings together scheme pullbacks and the definitions of thickenings,
including finite-order and first-order thickenings. These imports provide the
language for pulling back a surjective closed immersion along a map to its
ambient scheme.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace Thickening

end Thickening

namespace IsFirstOrderThickening

end IsFirstOrderThickening

namespace IsFiniteOrderThickening

end IsFiniteOrderThickening

end AlgebraicGeometry
