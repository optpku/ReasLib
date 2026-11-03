/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.GradedObject
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded objects as zero-differential cochain complexes

Every integer-graded object in a category with zero morphisms determines a cochain complex with
zero differential.  The construction is functorial and does not require an additive structure.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.GradedObject

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]

end CategoryTheory.GradedObject

end
