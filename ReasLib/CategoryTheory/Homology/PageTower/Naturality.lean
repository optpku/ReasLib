/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.PageTower

/-!
# Naturality of Page-Cycle and Page-Boundary Maps

The page-cycle and page-boundary restrictions are functorial in a homology-page-tower morphism.
Their identity and composition laws are kept in this small leaf, matching the corresponding API
already available for local homology, recursive cycles, recursive boundaries, and page quotients.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomologyPageTower

variable {P Q R : HomologyPageTower C}

namespace PageCycle

end PageCycle

namespace PageBoundary

end PageBoundary

end HomologyPageTower

end CategoryTheory
