/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import ReasLib.CategoryTheory.ShortComplex.Admissible

@[expose] public section

/-!
# Admissibility for Homological Complexes

This leaf relates relative admissibility for the canonical functor which
forgets differentials to termwise split morphisms and degreewise splittings.
It applies to arbitrary homological-complex shapes; cochain-complex and
differential-graded-module APIs are specializations.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

end

end HomologicalComplex
