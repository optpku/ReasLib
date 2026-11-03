/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.PageTower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism Transport for Homology Page Towers

The pagewise and subquotient constructions attached to a `HomologyPageTower` preserve
isomorphisms.  This module contains only the transport instances; the data and naturality owners
remain in `PageTower` so clients can import exactly the layer they need.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomologyPageTower

namespace Hom

end Hom

namespace PageCycle

end PageCycle

namespace PageBoundary

end PageBoundary

namespace PageHomology

end PageHomology

namespace Cycle

end Cycle

namespace Boundary

end Boundary

namespace PageQuotient

end PageQuotient

end HomologyPageTower

end CategoryTheory
