/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Resolution
import StacksCheckRecall

/-!
# Lemma 15.88.8

@stack 091G
-/

@[expose] public section

open CategoryTheory

/- Lemma 15.88.8 (091G): every derived object over a sequential varying-ring system has a
cochain representative whose stage evaluations are K-flat. -/

#check @SequentialInverseSystem.sequentialRingedModuleCochainEval
#check @CochainComplex.IsKFlat

end
