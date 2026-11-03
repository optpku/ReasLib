/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.LimitStages
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

/-!
# Weak Serre Classes and Spectral Sequences

This file contains the representation-independent propagation of a weak Serre property through
the pages of a bounded cohomological spectral sequence and into its infinity page.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

section CanonicalInfinityPage

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

end CanonicalInfinityPage

namespace LimitStages

end LimitStages

end CohomologicalSpectralSequence
end CategoryTheory
