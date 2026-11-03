/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Gerbe.Band
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 8.11.8

The chapter entry recalls the neutral Gerbe/Band owner.  The former Part16 module was a
construction-stage proof forest; its public mathematical surface is the canonical projection-level
abelianity class, the comparison predicate, and the global existence theorem exported by ReasLib.
-/

namespace CategoryTheory

/- Lemma 8.11.8 (0CJY): an abelian gerbe admits a global band. -/

#check @Functor.IsFibered.InGroupoids.Automorphism.IsAbelian

end CategoryTheory
