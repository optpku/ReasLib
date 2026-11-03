/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.ProjectiveBundle
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 45.6.1 (Projective space bundle formula): in the situation of a represented
projective bundle of a finite locally free rank-`r` module, the morphism
`∑ c_i : ⨁_{i=0}^{r-1} h(X)(-i) ⟶ h(P)` is an isomorphism in the category of motives. -/

