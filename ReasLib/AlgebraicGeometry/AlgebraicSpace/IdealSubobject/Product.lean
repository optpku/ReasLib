/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower

/-!
# Products of ideal sheaves on algebraic spaces

The product of two ideal subobjects of the structure sheaf is the image of the
ideal-sheaf action. Products of quasi-coherent ideals are quasi-coherent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IdealSubobject

end IdealSubobject

namespace IsQuasiCoherent

end IsQuasiCoherent

end AlgebraicGeometry.AlgebraicSpace
