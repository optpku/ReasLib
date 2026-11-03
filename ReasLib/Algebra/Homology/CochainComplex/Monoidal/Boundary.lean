/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Cohomology
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MC

# Boundary morphisms and cohomology products

This file records the sign relating the two connecting morphisms attached to compatible pairings
of short exact sequences of cochain complexes.  The cohomology products are explicit morphisms;
`CohomologyCup.IsInducedTo` records that they descend from the given chain-level pairings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex.CohomologyCup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
variable [MonoidalPreadditive C]
variable {SF SG : ShortComplex (CochainComplex C ℤ)} {H : CochainComplex C ℤ}
variable [HasTensor SF.X₁ SG.X₂] [HasTensor SF.X₂ SG.X₂]
variable [HasTensor SF.X₁ SG.X₃] [HasTensor SF.X₂ SG.X₁]
variable [HasTensor SF.X₃ SG.X₁]

end HomologicalComplex.CohomologyCup

end
