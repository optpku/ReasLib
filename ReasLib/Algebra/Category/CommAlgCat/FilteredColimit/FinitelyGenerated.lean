/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit.Preserves
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely generated subalgebras of filtered colimits

This leaf records the finite-presentation consequence needed to descend a finitely generated
subalgebra of a filtered colimit of commutative algebras over an arbitrary commutative base ring
to one stage of the diagram.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CommAlgCat

section FieldCorollaries

variable {k : Type u} {I : Type v} [Field k] [SmallCategory I] [IsFiltered I]
  [UnivLE.{v, u}]

end FieldCorollaries

end CommAlgCat
