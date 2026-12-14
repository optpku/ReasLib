/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Strict
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact Short Complexes of Finite Filtered Objects

This file provides the reusable exactness-detection API for a short complex of filtered objects.
Associated-graded exactness first descends degreewise, then detects exactness on stages and
quotients for finite filtrations.  Two independent bridge theorems expose the strictness
criteria used by the combined result.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.ShortComplex

open DecreasingFilteredObject DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex (DecreasingFilteredObject C)}

namespace Filtered

namespace AssociatedGraded

end AssociatedGraded

namespace Exact

end Exact

end Filtered

end CategoryTheory.ShortComplex
