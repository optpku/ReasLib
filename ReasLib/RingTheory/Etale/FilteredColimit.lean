/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.FilteredColimit.Algebra
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Etale algebras over filtered colimits

This leaf owns the arbitrary filtered-diagram form of the finite-stage descent
statement for etale algebras.  The neutral cocone-leg algebra structure is
provided by `CommRingCat.FilteredColimit.stageAlgebra`.
-/

open CategoryTheory Limits
open scoped TensorProduct

universe u w uJ vJ

namespace CommRingCat.FilteredColimit.Etale

variable {J : Type vJ} [Category.{uJ} J] [IsFiltered J]

end CommRingCat.FilteredColimit.Etale
