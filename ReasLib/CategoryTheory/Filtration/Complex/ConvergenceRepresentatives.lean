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

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.Complex.Representatives

/-!
# Representative Criteria for Filtered-Complex Convergence

This file connects the intrinsic convergence predicates for a filtered complex with the concrete
cycle and boundary representatives used in spectral-sequence calculations.  The core convergence
owner remains `Filtration/Complex/Convergence`; this leaf is only the representative-level view.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace FilteredComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

section LimitRepresentatives

variable [LocallySmall.{v} C] [WellPowered.{v} C]

namespace Cohomology.Representative

/-- The eventual boundary representative in degree `n` and filtration index `p`. -/
@[stacks 012V "eventual cohomology boundary representative"]
noncomputable abbrev eventualBoundary (K : FilteredComplex C) (n p : ℤ)
    [HasCoproducts.{v} C] :
    Subobject ((K.X n).X) :=
  (K.d (n - 1) n).eventualBoundaryRepresentative p

/-- The eventual cycle representative in degree `n` and filtration index `p`. -/
@[stacks 012V "eventual cohomology cycle representative"]
noncomputable abbrev eventualCycle (K : FilteredComplex C) (n p : ℤ)
    [HasWidePullbacks.{v} C] :
    Subobject ((K.X n).X) :=
  (K.d n (n + 1)).eventualCycleRepresentative p

end Cohomology.Representative

variable [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The representative criterion for weak convergence: eventual boundaries and cycles agree with
the intrinsic boundary and cycle representatives in every degree and filtration index. -/
@[stacks 012V "representative criterion for weak convergence"]
def Cohomology.Representative.IsWeak (K : FilteredComplex C) : Prop :=
  ∀ n p : ℤ,
    Cohomology.Representative.eventualBoundary K n p =
        Cohomology.Representative.boundary K n p ∧
      Cohomology.Representative.cycle K n p =
        Cohomology.Representative.eventualCycle K n p

namespace Cohomology.Representative.IsWeak

variable {K : FilteredComplex C}

end Cohomology.Representative.IsWeak

end LimitRepresentatives

section CompleteSubobjects

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The representative criterion saying that the induced cohomology filtration is separated and
exhaustive in every degree. -/
@[stacks 012V "representative criterion for the induced cohomology filtration"]
def Cohomology.Representative.IsSeparatedExhaustive (K : FilteredComplex C) : Prop :=
  ∀ n : ℤ,
    Order.Filtration.Subquotient.IsSeparatedExhaustive (K.X n).filtration.toDecreasing
      (imageSubobject ((K.d (n - 1) n).hom)) (kernelSubobject ((K.d n (n + 1)).hom))

namespace Cohomology.Representative.IsSeparatedExhaustive

variable {K : FilteredComplex C}

end Cohomology.Representative.IsSeparatedExhaustive

end CompleteSubobjects

section LimitRepresentatives

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

namespace Cohomology.Representative.IsWeak

variable {K : FilteredComplex C}

end Cohomology.Representative.IsWeak

end LimitRepresentatives

end FilteredComplex
end CategoryTheory
