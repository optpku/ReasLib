/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect.ResidueField
import StacksCheckRecall

/-!
# Lemma 15.84.9

@stack 0DJH
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

noncomputable section

universe u

/- Lemma 15.84.9 (0DJH): the reusable owner keeps the finite-presentation hypothesis together
with the chosen polynomial presentation and states the fiber vanishing on the canonical localized
derived restriction. -/

/- The first canonical map used by the owner is derived extension from `A` to `A_q`. -/
#check @ModuleCat.derivedExtensionOfScalars

/- The localized object is then viewed over `R_p` and over `R` by derived restriction. -/
#check @ModuleCat.derivedRestrictionOfScalars

/- The fiber hypothesis uses the canonical prime-residue-field homology object. -/

end
