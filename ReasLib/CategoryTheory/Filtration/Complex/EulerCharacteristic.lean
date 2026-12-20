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
public import ReasLib.CategoryTheory.Homology.SpectralSequence.EulerCharacteristic

/-!
# Euler Characteristics of Filtered Complexes

This filtered-complex layer compares cohomology with the generic page support, weak-Serre closure,
and Euler-characteristic API owned by `Homology/SpectralSequence/EulerCharacteristic`.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex.Cohomology.Support

/-- The degrees in which the cohomology of a filtered complex is nonzero. -/
@[stacks 0BDW "nonzero cohomology support of a filtered complex"]
def nonzero (K : FilteredComplex C) : Set ℤ :=
  {n | ¬ IsZero ((underlying K).homology n)}

/-- A finite set supports the cohomology when every cohomology object outside it is zero. -/
@[stacks 0BDW "finite cohomology support of a filtered complex"]
def IsSupport (K : FilteredComplex C) (support : Finset ℤ) : Prop :=
  ∀ ⦃n : ℤ⦄, n ∉ support → IsZero ((underlying K).homology n)

end FilteredComplex.Cohomology.Support

namespace FilteredComplex.Cohomology.PageClosure

end FilteredComplex.Cohomology.PageClosure

namespace FilteredComplex.Cohomology.Euler

end FilteredComplex.Cohomology.Euler

end CategoryTheory
