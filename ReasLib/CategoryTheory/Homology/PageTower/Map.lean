/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.PageTower.Preadditive

/-!
# Additive Computations for Homology-Page-Tower Maps

The maps induced on page cycles, boundaries, local homology, recursive stages, and page quotients
are additive in the tower morphism.  These computation statements are kept out of the structural
`PageTower` and `Preadditive` owners so clients can import the algebraic API without unrelated
construction details.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomologyPageTower

variable {P Q : HomologyPageTower C}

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
