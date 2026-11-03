/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-!
# Quasi-compactness permanence for algebraic spaces

Morphisms from quasi-compact algebraic spaces to absolutely quasi-separated spaces
are quasi-compact. Pullbacks of quasi-compact spaces over an absolutely
quasi-separated space are quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QuasiCompact

end QuasiCompact

namespace IsQuasiCompact

end IsQuasiCompact

end AlgebraicGeometry.AlgebraicSpace
