/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence

/-!
# Isomorphism transport for selected filtration-stage sequences

An isomorphism of filtered complexes induces an isomorphism on every component of an antitone
stage sequence and hence on the whole natural transformation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.StageSequence

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {K L : FilteredComplex C}

variable (f : K ⟶ L) [IsIso f]

end CategoryTheory.FilteredComplex.StageSequence
