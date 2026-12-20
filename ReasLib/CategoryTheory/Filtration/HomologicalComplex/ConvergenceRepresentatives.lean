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

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Convergence
public import ReasLib.Order.Filtration

/-!
# Representative Criteria for Filtered Differential Objects

This leaf relates the intrinsic convergence predicates for a filtered differential object to
the cycle and boundary representatives inside its underlying object.  It is the one-object
analogue of `Filtration/Complex/ConvergenceRepresentatives`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) (ComplexShape.refl PUnit.{1}))

namespace Homology.Filtration

/-- The representative in the underlying object of the `p`-th stage of the filtration induced
on homology. -/
@[stacks 012J "representatives of the induced homology filtration"]
def representative (p : ℤ) : Subobject ((K.X PUnit.unit).X) :=
  Order.Filtration.Subquotient.representative (K.X PUnit.unit).filtration.toDecreasing
    (imageSubobject (differential K).hom) (kernelSubobject (differential K).hom) p

end Homology.Filtration

section CompleteSubobjects

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

namespace Homology.Filtration

/-- The representative criterion for separatedness and exhaustiveness of the filtration induced
on the homology of a filtered differential object. -/
@[stacks 012J "representative criterion for the induced homology filtration"]
def criterion : Prop :=
  Order.Filtration.Subquotient.IsSeparatedExhaustive (K.X PUnit.unit).filtration.toDecreasing
    (imageSubobject (differential K).hom) (kernelSubobject (differential K).hom)

end Homology.Filtration

end CompleteSubobjects

end HomologicalComplex.Filtered
end CategoryTheory
