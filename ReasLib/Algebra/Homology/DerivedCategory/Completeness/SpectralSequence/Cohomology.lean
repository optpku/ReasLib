/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.SpectralSequence.Filtered
import Mathlib.Tactic.CrossRefAttribute

/-!
# The cohomology spectral sequence for derived completion

Applying the filtered derived-completion construction to the canonical truncation filtration gives
a bounded spectral sequence whose second page is the cohomology of the completed cohomology
modules and whose abutment is the cohomology of the derived completion.

@stack 0BKE
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DerivedCategory.DerivedCompletion

variable {A : Type u} [CommRing A]
variable [LocallySmall.{0} (ModuleCat A)] [WellPowered.{0} (ModuleCat A)]

namespace CohomologySpectralSequence

end CohomologySpectralSequence

end DerivedCategory.DerivedCompletion
