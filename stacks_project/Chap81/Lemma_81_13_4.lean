/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing.Factorization
import StacksCheckRecall

/-!
# Lemma 81.13.4

In Situation 81.13.2 with `X` quasi-compact, the sequential coequalizer system
of 81.13.3.1 is eventually factorable through a closed immersion of the ambient
space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing

/- Lemma 81.13.4: in Situation 81.13.2 with `X` quasi-compact, the sequential
coequalizer system of 81.13.3.1 is eventually factorable: for all `n` large enough
there exists `m` such that the transition map `X_n ⟶ X_{n + m}` factors through a
closed immersion `X ⟶ X_{n + m}`. The Lean object `(system f i h_iso).obj n` is the
Stacks stage `X_{n+1}`. -/

/- The witnessing closed immersion in
`systemMap_eventually_factorsThrough_closedImmersion` may be taken as a section of
the structure morphism `toAmbient`. -/

end AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing
