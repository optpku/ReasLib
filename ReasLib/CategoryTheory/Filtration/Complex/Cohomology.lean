/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Homology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cohomology of Filtered Complexes

This is the cochain-facing bridge for the general `HomologicalComplex.Filtered.Homology` API.
The general owner handles arbitrary complex shapes; the names in this file retain the notation
used by filtered cochain-complex consumers without reimplementing the construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜]

namespace FilteredComplex

section Cohomology

variable [CategoryWithHomology 𝒜]

/-- The map on degree-`n` cohomology induced by `K.stageInclusion p`. -/
@[stacks 012P "stagewise cohomology map"]
noncomputable abbrev cohomologyMap (K : FilteredComplex 𝒜) (p n : ℤ) :
    (K.stage p).homology n ⟶ K.underlying.homology n :=
  HomologicalComplex.Filtered.Homology.map K p n

end Cohomology

section Filtration

variable [HasImages 𝒜] [CategoryWithHomology 𝒜]

namespace Cohomology.Filtration

section ZeroObject

variable [HasZeroObject 𝒜]

end ZeroObject

section Complete

variable [HasCokernels 𝒜]

end Complete

end Cohomology.Filtration

end Filtration

end FilteredComplex

end CategoryTheory
