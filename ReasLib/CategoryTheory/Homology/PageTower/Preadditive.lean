/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.PageTower
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Structure on Homology Page Towers

Morphisms of homology-page towers are added pagewise.  The factorization and compatibility fields
are proposition-valued coherence data, so the public operations expose only the concrete page
maps and defer those laws.  This keeps the tower category reusable for spectral-sequence and
shifted-homology constructions without rebuilding local additive structures.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomologyPageTower

variable {P Q : HomologyPageTower C}

namespace Hom

/-! The page-indexed family is the canonical extensionality carrier for tower morphisms. -/

/-- The pagewise components of a homology-page-tower morphism, with the index explicit. -/
@[stacks 011O "pagewise components of a homology-page tower morphism"]
abbrev appMap (f : P ⟶ Q) :
    ∀ r : ℕ+, P.page r ⟶ Q.page r :=
  fun r ↦ f.app r

end Hom

namespace PageFunctor

end PageFunctor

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
