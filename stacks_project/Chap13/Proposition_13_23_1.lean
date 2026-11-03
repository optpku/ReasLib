/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.InjectiveResolution
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe w v u

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-!
# Proposition 13.23.1

The canonical target is Mathlib's `DerivedCategory.Plus 𝒜`, not a
chapter-specific presentation.  ReasLib supplies the fully faithful
injective-homotopy embedding and its equivalence criterion.
-/

/- Proposition 13.23.1 (Stacks 013V): bounded-below complexes of injectives
compute the bounded-below derived category. -/

#check @HomotopyCategory.Plus.Injective.toDerived

end
