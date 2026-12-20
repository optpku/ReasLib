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

public import ReasLib.CategoryTheory.Filtration.Functors

/-! # The quotient projection as a natural transformation -/

@[expose] public section

namespace CategoryTheory.FilteredObject

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C]
  {I : Type*} [Category* I]

/-- Projection to the quotient by a given filtration step. -/
@[stacks 0121 "projection to a filtration quotient", simps]
noncomputable def forgetToQuot (i : I) : forget (C := C) ⟶ quot i where
  app A := quotπ i A
  naturality _ _ f := (quotπ_map i f).symm

end CategoryTheory.FilteredObject
