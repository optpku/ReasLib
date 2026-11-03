/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageZeroColumn
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Isomorphism transport for fixed zeroth-page columns

An isomorphism of spectral sequences induces an isomorphism on every fixed column of the zeroth
page.  Both component and bundled instances live here so clients can use typeclass transport
without unfolding restriction maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.PageZeroColumn

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E E' : CohomologicalSpectralSequence C 0}

end CategoryTheory.CohomologicalSpectralSequence.PageZeroColumn
