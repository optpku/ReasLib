/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence

/-!
# Negative filtration stages as a sequential diagram

This is the negative-integer specialization of
`FilteredComplex.StageSequence`.  It records the short names and component
formulas used by truncation towers without duplicating the generic sequence
machinery.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.NegStage

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- The filtration index used at stage `n` of the negative-stage diagram. -/
abbrev index (n : ℕ) : ℤ := -(n : ℤ)

/-- The `n`th negative filtration stage of a filtered complex. -/
abbrev obj (K : FilteredComplex A) (n : ℕ) : CochainComplex A ℤ :=
  K.stage (index n)

/-- The inclusion of the `n`th negative stage into the underlying complex. -/
@[stacks 0D8Z]
noncomputable abbrev ι (K : FilteredComplex A) (n : ℕ) :
    obj K n ⟶ K.underlying :=
  K.stageInclusion (index n)

/-- The map between negative stages induced by a morphism of filtered complexes. -/
noncomputable abbrev mapApp {K L : FilteredComplex A} (f : K ⟶ L) (n : ℕ) :
    obj K n ⟶ obj L n :=
  K.stageMap f (index n)

end CategoryTheory.FilteredComplex.NegStage
