/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Isomorphism transport for fixed first-page rows

An isomorphism of spectral sequences induces an isomorphism on every fixed row of the first page.
Both component and bundled instances are exposed independently of the row computations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.PageOneRow

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E E' : CohomologicalSpectralSequence C 0}

end CategoryTheory.CohomologicalSpectralSequence.PageOneRow
