/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Characterization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect Limits of Derived Module Towers

This is the reusable owner for Stacks Project Tag 0CQG.  It shares the tower, limit, and
base-change infrastructure with the pseudo-coherent theorem while keeping the property-specific
perfectness argument separate.
@stack 0CQG
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedTower.Perfect

variable {A : SequentialInverseSystem CommRingCat.{u}}

namespace Limit

end Limit

end CategoryTheory.ModuleCat.DerivedTower.Perfect
