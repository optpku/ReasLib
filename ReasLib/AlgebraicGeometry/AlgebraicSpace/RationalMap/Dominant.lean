/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic

/-!
# Dominant rational maps of algebraic spaces

A rational map of algebraic spaces is dominant when every representative
partial map has dominant underlying morphism.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace PartialMap

end PartialMap

namespace RationalMap

end RationalMap

namespace RationalMap.IsDominant

end RationalMap.IsDominant

namespace PartialMap

end PartialMap

end AlgebraicGeometry.AlgebraicSpace
