/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure
public import Mathlib.CategoryTheory.Triangulated.Subcategory

@[expose] public section

/-!
# Additive Extension Stages

This leaf packages finite iterated extensions of the additive closure of an
object property.  The natural-number-indexed construction is the primary
owner; the positive-indexed stage is the source-facing reindexing.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `n`-fold additive extension stage, where `n` counts extension operations. -/
@[stacks 0FX4]
abbrev additiveExtensionStageNat (P : ObjectProperty C) (n : ℕ) : ObjectProperty C :=
  (P.additiveClosure.extensionProductIter n).retractClosure

/-- The positive source-facing additive extension stage, indexed so that stage `1` has no
extension operation. -/
@[stacks 0FX4]
abbrev additiveExtensionStage (P : ObjectProperty C) (n : ℕ+) : ObjectProperty C :=
  additiveExtensionStageNat P n.natPred

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

end

end CategoryTheory.ObjectProperty
