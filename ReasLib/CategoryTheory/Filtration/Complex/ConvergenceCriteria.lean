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

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence

/-!
# Stagewise Criteria for Filtered-Complex Convergence

@stack 0BK5

Eventual vanishing of stage cohomology above and eventual stabilization below give boundedness
of the page-one tail, finite induced cohomology filtrations, and convergence of an associated
spectral sequence.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace FilteredComplex
namespace StageCohomology

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In each degree, the cohomology of sufficiently high filtration stages vanishes. -/
@[stacks 0BK5, stacks 0H7W "eventual vanishing of filtration-stage cohomology"]
def eventuallyVanishesAbove (K : FilteredComplex C) : Prop :=
  ∀ n : ℤ, ∃ p₀ : ℤ, ∀ ⦃p : ℤ⦄, p₀ ≤ p → IsZero ((Stage.complex K p).homology n)

/-- In each degree, sufficiently low filtration stages induce an isomorphism on cohomology. -/
@[stacks 0BK5, stacks 0H7W "eventual stabilization of filtration-stage cohomology"]
def eventuallyStabilizesBelow (K : FilteredComplex C) : Prop :=
  ∀ n : ℤ, ∃ p₁ : ℤ, ∀ ⦃p : ℤ⦄, p ≤ p₁ → IsIso (K.cohomologyMap p n)

end StageCohomology
end FilteredComplex
end CategoryTheory
