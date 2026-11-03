/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasModuleComparison

/-! # Quasi-coherent comparison on algebraic-space sites -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.AssociatedModule
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite.Hom

noncomputable section

universe u

/- Lemma 84.7.1 (1): The geometric sections rule satisfies fpqc descent. -/

/- Lemma 84.7.1 (1): The geometric sections rule satisfies fppf descent. -/

/- Lemma 84.7.1 (1): The geometric sections rule satisfies étale descent. -/

/- Lemma 84.7.1 (2): The sections rule agrees with pullback along π_X. -/

/- Lemma 84.7.1 (3): The sections rule agrees with pullback along a_X. -/

/- Lemma 84.7.1 (4): Pullback induces an equivalence of quasi-coherent module categories on the big étale site. -/

/- Lemma 84.7.1 (5): Pullback induces an equivalence of quasi-coherent module categories on the big fppf site. -/

/- Lemma 84.7.1 (6): Pushforward along ε_X identifies a_X-pullback with π_X-pullback. -/

/- Lemma 84.7.1 (6): Pushforward along a_X recovers the original module. -/

/- Lemma 84.7.1 (7): Positive higher direct images along ε_X vanish. -/

/- Lemma 84.7.1 (7): Positive higher direct images along a_X vanish. -/

end

end
