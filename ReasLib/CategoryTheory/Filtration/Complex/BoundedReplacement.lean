/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Square
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded Replacements of Finite Filtered Complexes

@stack 05S5

This file states the intrinsic replacement API for cochain complexes in finite filtered objects.
The hypotheses use the canonical cohomological support predicates on the associated graded
complex, while the conclusions use strict support after forgetting the filtration.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Finite.CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Replace

namespace GE

end GE

namespace LE

end LE

namespace Square

end Square

namespace Bounded

end Bounded

end Replace

end CategoryTheory.DecreasingFilteredObject.Finite.CochainComplex
