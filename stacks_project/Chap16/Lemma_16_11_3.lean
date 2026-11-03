/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Approximation.LocalArtinian
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 16.11.3: the source-facing theorem retains the complete polynomial
source-to-target factorization and the condition that the chosen ambient
element avoids the target prime.  The reusable refinement owner does not need
the latter condition. -/

/- The presentation-independent RingHom theorem is the reusable core of the
same refinement. -/
#check @RingHom.Artinian.PowerRefinement

/- The input factorisation itself is also presentation-independent; the
localized polynomial owner below is only its source-facing specialization. -/
#check @AlgHom.Factorisation.Artinian
#check @AlgHom.Factorisation.Artinian.ofMaps

/- Algebra-compatible consumers use the corresponding AlgHom owner without
repackaging a second copy of the ring-map diagram. -/
#check @AlgHom.Artinian.PowerRefinement
#check @AlgHom.Artinian.PowerRefinement.toRingHom

#check @Algebra.LocalArtinianApproximation.Factorisation.PowerRefinement

