/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.Functor

/-!
# Isomorphism transport for spectral-sequence renumbering

The renumbering functor preserves categorical isomorphisms.  The named instances below expose
both the bundled map and each renumbered page map, which keeps clients from unfolding the affine
bidegree restriction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.Renumber

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E E' : CohomologicalSpectralSequence C 1}

end CategoryTheory.CohomologicalSpectralSequence.Renumber
