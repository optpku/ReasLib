/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.VeryReasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Implications among relative conditions

Representable and quasi-separated morphisms of algebraic spaces are very reasonable.
Very reasonable morphisms are reasonable, reasonable morphisms are decent, and decent
morphisms have property (β).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace VeryReasonable

end VeryReasonable

namespace Reasonable

end Reasonable

namespace Decent

end Decent

namespace PropertyBeta

end PropertyBeta

end AlgebraicGeometry.AlgebraicSpace
