/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

namespace IsConstructibleEtaleSet

end IsConstructibleEtaleSet

namespace IsConstructibleEtaleAddCommGrp

end IsConstructibleEtaleAddCommGrp

namespace IsConstructibleEtaleModule

end IsConstructibleEtaleModule

end CategoryTheory.Sheaf
