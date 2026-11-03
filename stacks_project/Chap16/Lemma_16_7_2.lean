/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Resolution.PrincipalAnnihilator.RightControl

@[expose] public section

/- Lemma 16.7.2 is the source-facing existence view of generic singular
control on a finite common factorisation. -/

#check @AlgHom.CommonFactorisation.Finite.RightSingularControl

#check @Algebra.singularIdeal
#check @AlgHom.singularIdeal
#check @Module.IsTorsionStable
