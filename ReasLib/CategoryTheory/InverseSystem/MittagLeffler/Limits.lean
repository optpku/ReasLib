/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.AddCommGrp
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.CountableLimit
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.ShortExact

/-!
# Limits of sequential Mittag-Leffler systems

The statements here separate formal left exactness of limits from the additional
Mittag-Leffler hypothesis that supplies right exactness for sequential abelian-group systems.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

namespace ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A] [HasLimitsOfShape ℕᵒᵖ A]

end ShortComplex.ShortExact

namespace ModuleCat.ShortExact

variable {R : Type v} [Ring R]

end ModuleCat.ShortExact

namespace ShortComplex.ShortExact

end ShortComplex.ShortExact

namespace ComposableArrows.Exact

end ComposableArrows.Exact

end CategoryTheory
