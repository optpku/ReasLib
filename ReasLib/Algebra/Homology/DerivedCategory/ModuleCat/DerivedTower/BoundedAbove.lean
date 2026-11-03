/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.BoundedAbove
import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.BoundedAbove.R1
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Above Limits of Derived Module Towers

For a Cartesian tower over surjective ring transitions, epimorphy on top cohomology removes the
extra `R¹lim` degree from the coarse homotopy-limit bound.  Nilpotent transition kernels are used
only to propagate a fixed upper bound through an `AllOrTail` hypothesis.
@stack 09AU
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Filter

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedTower

variable {A : SequentialInverseSystem CommRingCat.{u}}

namespace BoundedAbove

end BoundedAbove

end CategoryTheory.ModuleCat.DerivedTower
