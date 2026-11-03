/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive computation for filtration-stage sequences

This leaf exposes the componentwise and bundled additive computations for maps of stage
sequences.  The construction of the sequence and its additive instance remain in their neutral
owner files.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.StageSequence

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : FilteredComplex C} (p : ℕ → ℤ) (hp : Antitone p)

end CategoryTheory.FilteredComplex.StageSequence
