/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Degree

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AbelianVariety

universe u

namespace AlgebraicGeometry.AbelianVariety

#check
  (AlgebraicGeometry.AbelianVariety.dimension :
    ∀ {k : Type u} [Field k] (A : SchemeOverField k) [GrpObj A]
      [AlgebraicGeometry.AbelianVariety A], ℕ)

end AlgebraicGeometry.AbelianVariety
