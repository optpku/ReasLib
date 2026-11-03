/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.OpenImmersion

@[expose] public section

universe u

/- Lemma 47.24.9: if `R` is Noetherian and `φ : R →+* R'` induces an open
immersion `Spec R' ⟶ Spec R`, then upper shriek along `φ` is naturally isomorphic
to derived extension of scalars along `φ`. -/

/- The principal-localization specialization of the open-immersion comparison. -/

