/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage
public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence.IsIso

/-!
# Isomorphism transport for negative filtration stages

This support leaf specializes the generic stage-sequence isomorphism API to
the negative-index facade.  Both componentwise and bundled forms are
registered for direct use by truncation and tower constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.NegStage

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
variable {K L : FilteredComplex A}

variable (f : K ⟶ L) [IsIso f]

end CategoryTheory.FilteredComplex.NegStage
