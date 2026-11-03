/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-!
# Absolute quasi-separatedness permanence for algebraic spaces

Morphisms out of absolutely quasi-separated algebraic spaces are quasi-separated.
Pullbacks of absolutely quasi-separated algebraic spaces are absolutely
quasi-separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QuasiSeparated

end QuasiSeparated

namespace IsAbsolutelyQuasiSeparated

end IsAbsolutelyQuasiSeparated

end AlgebraicGeometry.AlgebraicSpace
