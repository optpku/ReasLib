/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed Columns of the Zeroth Page of a Cohomological Spectral Sequence

The zeroth differential of a cohomological spectral sequence preserves the first bidegree.
This file packages a fixed column as an ordinary cochain complex. The embedding, object
comparisons, maps, and homology comparison are independent of any realization of the spectral
sequence, so they belong to the spectral-sequence owner rather than to filtered complexes.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

/-- The complex shape of the zeroth page, kept in the unreduced form used by
`CohomologicalSpectralSequence.page`. -/
abbrev pageZeroShape : ComplexShape (ℤ × ℤ) :=
  up' (⟨(0 : ℤ), 1 - 0⟩ : ℤ × ℤ)

namespace PageZeroColumn

end PageZeroColumn

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace PageZeroColumn

namespace Functor

end Functor

end PageZeroColumn

end CohomologicalSpectralSequence
end CategoryTheory
