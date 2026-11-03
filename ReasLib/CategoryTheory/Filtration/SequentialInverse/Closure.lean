/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import ReasLib.CategoryTheory.Filtration.SequentialInverse

/-!
# Closure principles for sequential inverse filtrations

This file records the generic induction principle behind applications of sequential inverse
filtrations.  Domain-specific notions such as property I remain in their own libraries.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseFiltration

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end CategoryTheory.SequentialInverseFiltration
