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

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Representatives
public import ReasLib.Order.Filtration
public import ReasLib.CategoryTheory.Filtration.Morphism.LimitRepresentatives

/-!
# Convergence for Filtered Differential Objects

This file owns weak convergence and abutment for a filtered differential object.  These
properties depend only on the filtered differential object and its eventual representative
subobjects, not on a chosen presentation of an associated spectral sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) (ComplexShape.refl PUnit.{1}))

section CompleteSubobjects

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

end CompleteSubobjects

section LimitRepresentatives

namespace Homology.Convergence

/-- Relative to explicit limit representatives, a filtered differential object weakly converges
to homology when the eventual boundary and cycle representatives agree with the intrinsic
homology representatives in every filtration degree. -/
@[stacks 012I "weak convergence along explicit limit representatives"]
def IsWeakAlong
    (L : FilteredObject.Hom.LimitRepresentatives (differential K)) : Prop :=
  ∀ p : ℤ,
    L.boundary p = Homology.Representative.boundary K p ∧
      Homology.Representative.cycle K p = L.cycle p

/-- A filtered differential object weakly converges to its homology when it admits explicit
eventual representatives satisfying the intrinsic boundary and cycle equalities. -/
@[stacks 012I "weak convergence of a filtered differential object"]
def IsWeak : Prop :=
  ∃ L : FilteredObject.Hom.LimitRepresentatives (differential K), IsWeakAlong K L

end Homology.Convergence

end LimitRepresentatives

end HomologicalComplex.Filtered
end CategoryTheory
