/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect.ResidueField
import StacksCheckRecall

/-!
# Lemma 15.84.10

@stack 0GHJ
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 15.84.10 (0GHJ): relative perfectness over a flat finitely presented base is detected
by boundedness below of the object and of every derived residue-field fiber. -/

/- The intrinsic predicate combines pseudo-coherence over the algebra with finite Tor dimension
after derived restriction to the base. -/

/- Residue-field fibers are formed by the canonical derived extension functor. -/
#check @ModuleCat.derivedExtensionOfScalars

end
