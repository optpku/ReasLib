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

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
public import ReasLib.CategoryTheory.Filtration.Complex.KInjective
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Stage cohomology conditions for filtered right-derived functors

This file records the eventual vanishing and stabilization hypotheses used by convergence criteria.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace StageCohomology

/-- In every degree, the right-derived cohomology of sufficiently high filtration stages
vanishes. -/
@[stacks 0BKK "eventual vanishing of filtered right-derived cohomology"]
def eventuallyVanishesAbove (K : FilteredComplex A) : Prop :=
  ∀ n : ℤ, ∃ p₀ : ℤ, ∀ ⦃p : ℤ⦄, p₀ ≤ p → IsZero (cochainCohomology F (Stage.complex K p) n)

/-- In every degree, sufficiently low filtration stages induce isomorphisms on right-derived
cohomology. -/
@[stacks 0BKK "eventual stabilization of filtered right-derived cohomology"]
def eventuallyStabilizesBelow (K : FilteredComplex A) : Prop :=
  ∀ n : ℤ, ∃ p₁ : ℤ, ∀ ⦃p : ℤ⦄, p ≤ p₁ →
    IsIso (cochainCohomologyMap F (Stage.inclusion K p) n)

end StageCohomology

end CategoryTheory.FilteredComplex.RightDerived
