/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Complex.NegStage.Map
public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence

/-! # Additivity of the negative-stage functor -/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered

namespace CategoryTheory.FilteredComplex.NegStage

variable {C : Type*} [Category* C] [Preadditive C]

/-- Taking the entire sequence of negative filtration stages is additive. -/
@[stacks 0D8Z "additivity of the sequence of negative stages"]
instance : (functor (C := C)).Additive where
  map_add := by
    intro K L f g
    apply NatTrans.ext
    funext n
    exact (Stage.functor (-(n : ℤ))).map_add

end CategoryTheory.FilteredComplex.NegStage
