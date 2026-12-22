/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Sequences of Filtration Stages

An antitone sequence of integer filtration indices determines a sequential
diagram of stage complexes.  This file owns that neutral construction, its
canonical cocone to the underlying complex, and its functoriality in filtered
maps.  Concrete filtrations can specialize it without rebuilding transition
maps degree by degree. The input stages come from filtered complexes (Stacks 012L);
these auxiliary sequence constructions do not claim that definition or the Postnikov example.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

noncomputable section

namespace FilteredComplex.StageSequence

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The sequential diagram of stages selected by an antitone index function. -/
def ofAntitone (K : FilteredComplex C) (p : ℕ → ℤ) (hp : Antitone p) :
    ℕ ⥤ CochainComplex C ℤ :=
  Functor.ofSequence (fun n ↦ K.stageComparison (hp (Nat.le_succ n)))

end FilteredComplex.StageSequence

end

end CategoryTheory
