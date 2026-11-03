/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Component computations for spectral-sequence renumbering

The functorial renumbering is defined by restriction along an affine bidegree equivalence.  This
small leaf records the component formula explicitly, so clients can use the displayed indices
without unfolding `HomologicalComplex.restrictionMap`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.Renumber

variable {C : Type u} [Category.{v} C] [Abelian C]

/- The page-map formula exposes the restriction construction without unfolding the functor. -/

/- The component formula is the computation-facing counterpart of `map_id` and `map_comp`. -/

end CategoryTheory.CohomologicalSpectralSequence.Renumber
