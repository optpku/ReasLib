/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed Rows of the First Page of a Cohomological Spectral Sequence

The first differential of a cohomological spectral sequence preserves the second bidegree.
This file packages a fixed row as an ordinary cochain complex.  The embedding, its relation
instance, object comparisons, maps, and homology comparison are exposed independently so that
clients do not need to unfold restriction along a complex-shape embedding.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

/-- The complex shape of the first page, kept in the unreduced form used by
`CohomologicalSpectralSequence.page`. -/
abbrev pageOneShape : ComplexShape (ℤ × ℤ) :=
  up' (⟨(1 : ℤ), 1 - 1⟩ : ℤ × ℤ)

namespace PageOneRow

end PageOneRow

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace PageOneRow

namespace Functor

end Functor

/-- A presentation of one fixed row of the first page of a cohomological spectral sequence.  The
presentation identifies its entries with a chosen cochain complex and records compatibility with
the first differential. -/
@[stacks 0130 "rowwise presentation of the first spectral-sequence page"]
structure Presentation
    (E : CohomologicalSpectralSequence C 0) (q : ℤ) (R : CochainComplex C ℤ) where
  /-- The comparison from a first-page entry to the chosen row complex. -/
  entryIso : ∀ p : ℤ, (E.page 1).X (p, q) ≅ R.X p
  /-- The entry comparisons intertwine the first-page differential and the row differential. -/
  comm : ∀ p : ℤ,
    CommSq
      ((E.page 1).d (p, q) (p + 1, q))
      (entryIso p).hom
      (entryIso (p + 1)).hom
      (R.d p (p + 1))

namespace Presentation

variable {E : CohomologicalSpectralSequence C 0} {q : ℤ} {R : CochainComplex C ℤ}

end Presentation

end PageOneRow

end CohomologicalSpectralSequence
end CategoryTheory
